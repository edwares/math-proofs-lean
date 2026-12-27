import sys,os,tempfile,subprocess as sp,hashlib,json,shutil,re
from pathlib import Path as P
from concurrent.futures import ThreadPoolExecutor
if not __debug__ or sys.byteorder!='little':raise RuntimeError('Use normal Python on a little-endian system')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
root=P(__file__).resolve().parent
manifest=json.loads((root/'SHA256.json').read_text())
for name,digest in manifest.items():
 if sha(root/name)!=digest:raise RuntimeError('Failed integrity check '+name)
print('Manifest passed',len(manifest),flush=True)
def run(*args):
 return sp.run(list(map(str,args)),check=True,stdout=sp.PIPE,text=True).stdout.strip()
def build(p):
 exe=p.stem
 flags=['-fsanitize=undefined','-fno-sanitize-recover=undefined'] if exe=='referee_oracle_control' else []
 run('g++','-std=c++17','-O3','-march=native',*flags,p,'-o',exe)
def compare(s):
 a=[tuple(sorted(map(int,l.split()))) for l in P(s).read_text().splitlines()]
 assert len(set(a))==len(a) and all(len(set(x))==len(x)==5 and min(x)>=0 and max(x)<462 for x in a)
 return set(a)
def branch(b):
 n=b['branch'];f=f'results_v3/{n}.bin';prev=None
 actual=run('./verify','literals/'+n).split()
 assert len(actual)==3 and actual[0]=='literals/'+n and int(actual[1])==b['pairs'] and int(actual[2])>=b['pairs']
 for exe,key,ext in [('scan','counts','dat'),('local','local','local'),('finish','final','final')]:
  dest=P(n+'.'+ext)
  result=run('./'+exe,f,dest,*([prev] if prev else [])).split()
  assert result[0]==f and list(map(int,result[1:]))==expected[n][key]
  assert dest.stat().st_size==4*int(result[2]) and sha(dest)==expected[n]['hash_'+ext]
  if prev:assert prev.stat().st_size==4*int(result[1])
  prev=dest
 assert not prev.stat().st_size
 count=expected[n]['local'][1]
 if count:
  line=run('./referee_remainder',f,n+'.local')
  assert re.fullmatch(re.escape(n)+r'\.local checked='+str(count)+r' unresolved=0 nodes=\d+',line)
 return n,b['pairs'],count
with tempfile.TemporaryDirectory() as tmp,ThreadPoolExecutor(max_workers=int(os.getenv('JOBS','6'))) as pool:
 os.chdir(tmp)
 for name in manifest:
  if P(name).suffix in ['.py','.cpp','.hpp','.json']:shutil.copyfile(root/name,name)
 sys.path.insert(0,tmp)
 from campaign import p_link_model
 print(sys.version,run('g++','-dumpfullversion'),flush=True)
 list(pool.map(build,P('.').glob('*.cpp')))
 print(run('./controls'),run('./referee_oracle_control'),flush=True)
 out=P('results_v3');out.mkdir();P('results_v2').mkdir()
 print(run('./referee_local'),flush=True)
 for h in range(3):
  _,C,R=p_link_model(h);m=[0]*len(C)
  for j,(ix,*_) in enumerate(R[1:]):
   for i in ix:m[i]|=1<<j
  p=P('input');p.write_text(f'462 {len(R)-1}\n'+''.join(f'{a} {sum(1<<x for x in b)}\n' for a,b in zip(m,C)))
  u=out/f'link_sets_{h}.txt';v=out/f'link_audit_sets_{h}.txt'
  assert json.loads(run('./enumerate_links',p,u,0))['complete']
  assert json.loads(run('./audit_link_enum',p,v))['complete']
  assert compare(u)==compare(v)==compare(f'referee_local_{h}.txt') and len(compare(u))==[0,1026,4416][h]
 P('results_v2/two_root_frontier.json').write_text(run(sys.executable,'two_root_orbits.py'))
 for script in ['branch_frontier.py','referee_structure.py','literals.py']:print(run(sys.executable,script),flush=True)
 branches=json.loads((out/'branches.json').read_text());expected=json.loads(P('expected.json').read_text())
 assert len(branches)==41 and {b['branch'] for b in branches}==set(expected)=={f'c{h}_{i:02d}' for h,l in [(1,22),(2,19)] for i in range(1,l+1)}
 for bad in [b'',b'1026\n-1\n',b'1026\n15 30',P('literals/c1_01').read_bytes()+b'x']:
  P('bad').write_bytes(bad);assert sp.run(['./verify','bad']).returncode==2
 P('bad').write_bytes(b'abc')
 assert sp.run(['./finish','results_v3/c1_01.bin','dummy','bad']).returncode==2
 print('Invalid inputs rejected',flush=True)
 results=[]
 for result in pool.map(branch,sorted(branches,key=lambda b:-b['pairs'])):
  print(*result,flush=True);results.append(result)
 assert len(results)==41 and sum(t[1] for t in results)==301742136 and sum(t[2] for t in results)==35976
 stages=[('counts',0),('counts',1),('local',1),('final',1)]
 for (key,i),target in zip(stages,[(49797267,39),(978816,27),(35976,15),(0,0)]):
  counts=[expected[n][key][i] for n,_,_ in results]
  assert (sum(counts),sum(c>0 for c in counts))==target
  print('Staged',key,i,'choices',target[0],'branches',target[1])
 print('PASS 41 branches, 301742136 pairs, 35976 whole-block checks, no completions')
