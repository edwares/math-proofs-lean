"""External cross-check of the actual Lean catalogues, not a Lean proof."""
from pathlib import Path
import re
from itertools import product, combinations
from trace_counts import count

G=Path(__file__).resolve().parent.parent/'formal/LeapsInBounds/Proofs/Geo'
modules={1:'OneData',2:'ClassTwo',3:'Catalog',4:'ClassFour',6:'ClassSix'}
common=(G.parent/'C1584/Align.lean').read_text().split('def representatives :')[1].split('def cols')[0]
common=[tuple(map(int,x.split(','))) for x in re.findall(r'=> \[([\d, ]+)\]',common)]
assert len(common)==6

def read(k):
    text=(G/(modules[k]+'.lean')).read_text().split(':= addSwaps ',1)[1].split('\n\n',1)[0]
    swaps=[int(text.split()[0])]+list(map(int,re.findall(r'addSwaps (\d+)',text)))
    bases=[tuple(map(int,x.split(','))) for x in re.findall(r'\[([\d, ]+)\]',text)]
    assert bases and all(len(b)==8 for b in bases)
    for i in reversed(swaps):
        assert common[k-1][i]==common[k-1][i+1]
        def swap(x):
            return x^(3<<i) if (x>>i)&3 in (1,2) else x
        bases+=[tuple(map(swap,b)) for b in bases]
    return swaps,bases

def expand(b):
    return product(*[[r] if r.bit_count()==7 else
        [r | 1<<i for i in range(13) if not (r>>i)&1] for r in b])

def patterns(k):
    swaps,_=read(k)
    allowed=[i for i,x in enumerate(common[k-1]) if x.bit_count()==3]
    for n in range(6,len(allowed)+1):
        for s in combinations(allowed,n):
            if all(i+1 not in s or i in s for i in swaps):
                yield s

def test(k):
    swaps,bases=read(k)
    family={tuple(sorted(b)) for t in bases for b in expand(t)}
    def inspect(order,priv):
        rows=tuple(sorted(sum(1<<i for i,p in zip(order,priv) if p&(1<<j)) for j in range(8)))
        if rows not in family:
            raise RuntimeError((k,order,priv,rows))
    runs=[]
    for s in patterns(k):
        stats=count(s,True,common[k-1],inspect)
        runs.append((sum(stats),stats[-1],sum(1<<i for i in s)))
    print(k,len(bases),len(family),len(runs),sum(n for n,_,_ in runs),
          sum(q for _,q,_ in runs),*max(runs),flush=True)

if __name__=='__main__':
    print('class bases expansions patterns nodes leaves maxNodes maxLeavesAtPeak maskAtPeak')
    for k in modules:
        test(k)
