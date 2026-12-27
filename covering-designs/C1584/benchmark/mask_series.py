"""Masks for the other four classes. The Lean inclusion check is mandatory."""
from all_sides import patterns,common,read,count
from functools import lru_cache

names={1:'StarTable.ClassOne.catalog',2:'catalogTwo',4:'catalogFour',6:'catalogSix'}

@lru_cache(maxsize=None)
def groups(k):
    rows=sorted((sum(count(s,True,common[k-1])),sum(1<<i for i in s)) for s in patterns(k))
    out=[]
    g=[]
    total=0
    for n,m in rows:
        if (total+n>650 or len(g)>=20) and g:
            out.append(g)
            g=[]
            total=0
        g.append((n,m))
        total+=n
    if g:
        out.append(g)
    return out

def show(ns):
    return '['+','.join(map(str,ns))+']'

def script():
    print('''import LeapsInBounds.Proofs.Geo.Mask

namespace C1584.Geo.CheckAll
set_option maxHeartbeats 1000000000
set_option maxRecDepth 65536
set_option Elab.async false
''')
    for k in names:
        pairs=show(sorted(read(k)[0]))
        ms=[m for g in groups(k) for _,m in g]
        print(f'def list{k} : List Nat := {show(ms)}')
        print(f'theorem cover{k} : included {k-1} {pairs} list{k} = true := by decide +kernel')
        print(f'theorem count{k} : list{k}.length = {len(ms)} := by decide +kernel')
        print(f'#print axioms cover{k}\n')
    print('end C1584.Geo.CheckAll')

if __name__=='__main__':
    script()
