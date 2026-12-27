# Rebuild both link families from the audit enumeration and verify the seed,
# all rooted triples, shared blocks, and mapping for each case.
from itertools import combinations
from pathlib import Path
import json
O=Path('results_v3')
V=set(range(14))
D=Path('literals');D.mkdir(exist_ok=True)
families={}
for c in (1,2):
 rows=list(combinations(range(3,14),5))
 family=[tuple(sum(1<<(v-2) for v in rows[int(i)]) for i in l.split()) for l in (O/f'link_audit_sets_{c}.txt').read_text().splitlines()]
 assert len(set(family))==len(family)=={1:1026,2:4416}[c]
 families[c]=family
front=json.loads((Path('results_v2/two_root_frontier.json')).read_text())['cases']
for b in json.loads((O/'branches.json').read_text()):
 h=b['case_p'];j=b['case_q'];mp=b['mapping'];name=b['branch']
 assert b['fixed']==front[h-1]['records'][int(name[-2:])-1]['fixed']
 assert set(mp)==V and mp[:2]==[1,0]
 F=list(map(set,b['fixed']))
 with (D/name).open('w') as f:
  for k,perm,r in [(h,list(range(14)),0),(j,mp,1)]:
   u={6+i for i in range(k)}|{10+i for i in range(4-k)}
   expected=[{0,1,*range(a,a+4)} for a in (2,6,10)]+[{0,2}|u,{0,2}|(set(range(6,14))-u)]
   assert {frozenset(perm[t] for t in s) for s in expected}=={frozenset(s) for s in F if r in s}
   fixed=[sum(1<<(v-2) for v in s if v>=2) for s in F if r in s]
   lookup={z:sum(1<<(perm[i+2]-2) for i in range(12) if z>>i&1) for z in set(t for row in families[k] for t in row)}
   print(len(families[k]),file=f)
   for row in families[k]:print(*fixed,*(lookup[z] for z in row),file=f)
