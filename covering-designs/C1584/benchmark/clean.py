"""One clean proof build in a new directory, extendible by immutable modules.

From formal/ use lake env python3 -B ../benchmark/clean.py OUT Geo.Progress
(or stable dependencies first). OUT must initially be absent. Retain all logs.
A repeat call only accepts exact input, dependency and artifact hashes. No
development project object directory is in the clean search path.
"""
from pathlib import Path
import argparse
import fcntl
import hashlib
import json
import os
import re
import resource
import subprocess
import tempfile
import time

P = 'LeapsInBounds.Proofs.'
ST = 'LeapsInBounds.Statements.CoveringDesign'
FIXED = {ST: '41c18332656a57747f3a5e467cdb118fe3e32323a68f21fc4689f939d192802e',
         'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
         'lake-manifest.json': '2bbe6c7b69b7c707d9f7786270f38950a5d6474fce91b679afa06015253c502b'}
MEM = Path('/sys/fs/cgroup/memory.current')
IMPORT = re.compile(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)',re.M)
FORBID = re.compile(r'\b(native_decide|ofReduceBool|sorryAx|sorry|admit|axiom|skipKernelTC|unsafe)\b')

def path(m):
    return Path(m.replace('.', '/')+'.lean')

def sha(data):
    return hashlib.sha256(data).hexdigest()

def digest(file):
    return sha(Path(file).read_bytes())

def package():
    for name,expected in FIXED.items():
        if digest(path(ST) if name==ST else name)!=expected:
            raise ValueError('changed input '+name)
    deps=[]
    sysroot=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
    for s in os.environ['LEAN_PATH'].split(os.pathsep):
        d=Path(s).resolve()
        if d==Path('.lake/build/lib/lean').resolve():
            continue
        if not (d.is_relative_to(Path('.lake/packages').resolve()) or d==sysroot/'lib/lean'):
            raise ValueError('unexpected LEAN_PATH entry '+s)
        if (d/'LeapsInBounds').exists():
            raise ValueError('project objects in external dependencies')
        deps.append(str(d))
    return dict(fixed=FIXED, deps=deps, lean=digest(sysroot/'bin/lean'),
                version=subprocess.check_output(['lean','--version'],text=True).strip(),
                mathlib=subprocess.check_output(['git','-C','.lake/packages/mathlib',
                                                  'rev-parse','HEAD'],text=True).strip())

class Clean:
    def __init__(self, out):
        low,high=resource.getrlimit(resource.RLIMIT_STACK)
        if low!=-1 and low<134217728:
            resource.setrlimit(resource.RLIMIT_STACK,(134217728,high))
        self.top=Path(out).resolve()
        self.lib=self.top/'lib'
        self.meta=self.top/'inputs.json'
        pkg=package()
        if pkg['mathlib']!='fc4f59e577feb1a4956671bc04ac18aaaf8cd842':
            raise ValueError('unexpected mathlib')
        if not self.top.exists():
            self.top.mkdir(parents=True)
            for d in (self.lib,self.top/'logs',self.top/'records'):
                d.mkdir()
            self.meta.write_text(json.dumps(pkg,sort_keys=True,indent=2)+'\n')
        elif json.loads(self.meta.read_text())!=pkg:
            raise ValueError('changed clean build inputs')
        self.env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(self.lib)]+pkg['deps']),
                      LEAN_NUM_THREADS='1',MIMALLOC_PURGE_DELAY='0')
        self.done={}
        self.tic=time.time()

    def record(self,m):
        return self.top/'records'/(m+'.json')

    def build(self,m,*,source=None,cap=0,reserve=0):
        if m in self.done:
            return self.done[m]
        if not (m.startswith(P) or m==ST):
            raise ValueError(m)
        src=path(m) if source is None else source
        data=src.read_bytes()
        text=data.decode()
        if FORBID.search(text):
            raise ValueError('restricted keyword in '+m)
        imports={n:self.build(n) for n in IMPORT.findall(text) if n.startswith('LeapsInBounds.')}
        inp=dict(module=m,source=sha(data),bytes=len(data),imports=imports,
                 inputs=digest(self.meta))
        rec=self.record(m)
        obj=self.lib/path(m).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        with (self.top/'logs'/(m+'.lock')).open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX)
            if not rec.exists():
                if obj.exists():
                    raise ValueError('untracked object '+m)
                if reserve and MEM.exists():
                    while int(MEM.read_text())+reserve*1000000>15100000000:
                        time.sleep(2)
                trial=Path(tempfile.mkdtemp(prefix=m+'.',dir=self.top/'logs'))
                log=trial/'lean.log'
                cmd=['lean','-j1','-s131072']
                if cap:
                    cmd.append(f'-M{cap}')
                if source is not None:
                    root=src.parents[len(path(m).parts)-1]
                    if root/path(m)!=src:
                        raise ValueError(src)
                    cmd.append('--root='+str(root))
                cmd+=['-o',str(trial/obj.name),str(src)]
                start=time.time()
                print('start',m,'log',log,flush=True)
                with log.open('xb') as f:
                    proc=subprocess.Popen(cmd,stdout=f,stderr=subprocess.STDOUT,env=self.env)
                    _,code,r=os.wait4(proc.pid,0)
                    proc.returncode=os.waitstatus_to_exitcode(code)
                finish=time.time()
                info=dict(inp=inp,cmd=cmd,log=str(log),log_sha=digest(log),
                          start=start,finish=finish,wall_s=round(finish-start,3),
                          user_s=round(r.ru_utime,3),sys_s=round(r.ru_stime,3),
                          max_rss_kib=r.ru_maxrss,exit=proc.returncode)
                print(m,'exit',proc.returncode,'wall',info['wall_s'],'rss',r.ru_maxrss,flush=True)
                (trial/'timing.json').write_text(json.dumps(info,sort_keys=True)+'\n')
                if (proc.returncode or not (trial/obj.name).is_file() or digest(src)!=inp['source']
                        or re.search(r'sorryAx|declaration uses .sorry.|error:',log.read_text())):
                    raise RuntimeError('failed '+m+' see '+str(log))
                outputs={}
                for artifact in sorted(trial.glob(obj.stem+'.*')):
                    dest=obj.parent/artifact.name
                    os.link(artifact,dest)
                    outputs[str(dest.relative_to(self.lib))]=digest(dest)
                info['outputs']=outputs
                with rec.open('x') as f:
                    f.write(json.dumps(info,sort_keys=True)+'\n')
            old=json.loads(rec.read_text())
            if old['inp']!=inp or old['exit']!=0 or digest(old['log'])!=old['log_sha']:
                raise ValueError('changed input or log '+m)
            if str(obj.relative_to(self.lib)) not in old['outputs']:
                raise ValueError('missing object '+m)
            for f,h in old['outputs'].items():
                if digest(self.lib/f)!=h:
                    raise ValueError('changed object '+f)
            self.done[m]=digest(rec)
            return self.done[m]

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('out',type=Path)
    parser.add_argument('roots',nargs='+')
    parser.add_argument('--reserve',type=int,default=0,help='MB of additional headroom')
    args=parser.parse_args()
    build=Clean(args.out)
    # Reserve for imports as well as for named targets.
    if args.reserve:
        from functools import partial
        build.build=partial(build.build,reserve=args.reserve)
    for root in args.roots:
        build.build(P+root)
    print('clean dependency closure',len(build.done),'modules including statement')
