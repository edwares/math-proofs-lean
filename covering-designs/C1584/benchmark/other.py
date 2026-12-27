"""Generate proofs of allOK for the integer lists in MaskLists.lean."""
import argparse
from mask_series import groups,names,show
from all_sides import modules

def label(k,i):
    return f'K{k}B{i:03}'

def source(k,i,g):
    ms=show([m for _,m in g])
    ident=label(k,i)
    return f"""import LeapsInBounds.Proofs.Geo.Mask
import LeapsInBounds.Proofs.Geo.{modules[k]}

namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

theorem pass{ident} : allOK {k-1} {names[k]} {ms} := by
  unfold allOK
  decide +kernel

#print axioms pass{ident}
end C1584.Geo.CheckAll
"""

def series(k,n):
    gs=groups(k)
    if n<1 or n>len(gs):
        raise ValueError((k,n,len(gs)))
    if k==2 and n==2:
        raise ValueError('Class 2 batches 2 and 3 share a kernel proof, choose 1 or >=3')
    terms=[label(k,i) for i in range(1,n+1)]
    if k==2 and n>=3:
        terms[1:3]=['TwoSample']
    imports=['MaskLists']+terms
    head=''.join('import LeapsInBounds.Proofs.Geo.'+m+'\n' for m in imports)
    def merged(a,b):
        if a==b:
            return 'sample2' if terms[a-1]=='TwoSample' else 'pass'+terms[a-1]
        h=(a+b)//2
        return f'(join {merged(a,h)} {merged(h+1,b)})'
    left=show([m for g in gs[n:] for _,m in g])
    kind=f'allOK {k-1} {names[k]}'
    rest=f'def rest{k} : List Nat := {left}'
    arg=f' (h : {kind} rest{k})' if left!='[]' else ''
    term=merged(1,len(terms))
    if arg:
        term=f'join {term} h'
    return head+f"""
namespace C1584.Geo.CheckAll
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000

{rest}

theorem finish{k}{arg} : {kind} list{k} :=
  {term}

#check finish{k}
#print axioms finish{k}
end C1584.Geo.CheckAll
"""

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('k',type=int,choices=names,nargs='?')
    p.add_argument('last',type=int,nargs='?')
    a=p.parse_args()
    if a.k is None:
        for k in names:
            gs=groups(k)
            print(k,len(gs),sum(map(len,gs)),gs[0])
    else:
        print(series(a.k,a.last or len(groups(a.k))),end='')
