from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import hashlib, json, struct
V=set(range(14)); O=set(range(2,14)); p,q,a=0,1,2
def f(s):return frozenset(s)
def seed(h):
 B=set(range(6,10)); C=set(range(10,14)); U=set(range(6,6+h))|set(range(10,14-h))
 return {f({0,1,2,3,4,5}),f({0,1}|B),f({0,1}|C),f({0,2}|U),f({0,2}|((B|C)-U))}
def apply(pi,s): return f(pi[i] for i in s)
def raw():
 G=[set(range(i,i+4)) for i in (2,6,10)]
 for b in O:
  X,Y=[z for z in G if b not in z]
  for u in combinations(sorted(X|Y),4):
   u=set(u); w=(X|Y)-u
   if u==X or u==Y or tuple(sorted(u))>tuple(sorted(w)):continue
   yield (b,f({q,b}|u),f({q,b}|w))
def image(pi,c): return (pi[c[0]],frozenset(apply(pi,s) for s in c[1:]))
branches=json.load(open('results_v3/branches.json'))
assert len(branches)==41
for h in (1,2):
 F=seed(h); B=range(6,10); C=range(10,14); G=[]
 # Generate all p,q,a-fixing permutations preserving the three p,q
 # blocks, then test the other two seed blocks directly.
 for x,b,c,swap in product(permutations(range(3,6)),permutations(B),permutations(C),(False,True)):
  pi=(0,1,2,*x,*(c if swap else b),*(b if swap else c))
  if {apply(pi,s) for s in F}==F:G.append(pi)
 space={(c[0],frozenset(c[1:])) for c in raw()}
 assert len(space)==408
 groups=[]
 for r in [r for r in branches if r['case_p']==h]:
  FF=set(map(f,r['fixed'])); extra=FF-F; b=r['second_neighbor']
  assert len(extra)==2 and all({1,b}<=s for s in extra)
  c=(b,*extra); rep=image(tuple(range(14)),c); assert rep in space
  orb={image(pi,c) for pi in G}
  assert orb<=space;groups.append(orb)
  pi=r['mapping'];assert len(pi)==14 and set(pi)==V and pi[:3]==[1,0,b]
  assert {apply(pi,s) for s in seed(r['case_q'])}=={s for s in FF if 1 in s}
 assert len(set.union(*groups))==sum(map(len,groups))==408
 print('case',h,'group size',len(G),'orbits',len(groups),'all raw',sum(map(len,groups)),flush=True)
w=json.load(open('known_upper_25.json'))['blocks']
print('witness label domain',sorted(set.union(*map(set,w))))
assert len(w)==len(set(map(f,w)))==25 and all(len(f(i))==6 for i in w)
universe=sorted(set.union(*map(set,w))); assert len(universe)==14
C=Counter(t for B in w for t in combinations(sorted(B),3))
assert set(C)==set(combinations(universe,3))
print('witness covers',len(C),'triples, multiplicity distribution',dict(Counter(C.values())),flush=True)

# Reconstruct feature binaries without using any supplied Python modules.
allrows=list(combinations(range(3,14),5))
P=list(combinations(sorted(O),2));T=list(combinations(sorted(O),3))
pid={e:i for i,e in enumerate(P)};tid={e:i for i,e in enumerate(T)}
def read_links(h):
 lines=Path(f'results_v3/link_sets_{h}.txt').read_text().splitlines()
 links=[]
 for line in lines:
  L=seed(h)|{f((0,*allrows[int(i)])) for i in line.split()}
  assert len(L)==10
  assert set.union(*(set(B) for B in L))==V
  assert all(any({0,*p}<=B for B in L) for p in combinations(range(1,14),2))
  links.append(L)
 return links
def feature(links):
 deg=[0]*12; pair=[0]*66; cov=0
 for B in links:
  b=sorted(B&O)
  for x in b:deg[x-2]+=1
  for e in combinations(b,2):pair[pid[e]]+=1
  for t in combinations(b,3):cov|=1<<tid[t]
 return bytes(deg)+bytes(pair)+cov.to_bytes(32,'little')
L={h:read_links(h) for h in (1,2)}
F1={h:b''.join(map(feature,L[h])) for h in (1,2)}
for r in branches:
 h,j,pi=r['case_p'],r['case_q'],r['mapping']
 shared=[set(i) for i in r['fixed'] if {0,1}<=set(i)]
 expect=struct.pack('<II',len(L[h]),len(L[j]))+bytes(sum(set(e)<=B for B in shared) for e in P)+F1[h]
 expect+=b''.join(feature([apply(pi,B) for B in links]) for links in L[j])
 assert expect==Path(f"results_v3/{r['branch']}.bin").read_bytes(),r['branch']
print('all 41 feature files exactly reconstructed',flush=True)
