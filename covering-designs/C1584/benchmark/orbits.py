"""Generate the rotations and the remaining lists, checked by Geo.OrbitCover.
From formal/ use python3 -B ../benchmark/orbits.py --write.
"""
from pathlib import Path
from functools import lru_cache
from collections import namedtuple
import argparse
from other import groups, names, show, label
from all_sides import common

G=Path('LeapsInBounds/Proofs/Geo')
ROWS={1:[0,2,1,3,4,6,5],4:[1,3,5,0,2,4,6],6:[0,4,3,6,5,1,2]}
PREFIX={1:24,4:1,6:1}
Plan=namedtuple('Plan','p q qi prefix groups')

def move(m,p):
    return sum(((m>>i)&1)<<j for i,j in enumerate(p))

@lru_cache(None)
def plan(k):
    p=ROWS[k]
    src=list(common[k-1])
    dest=[move(a,p) for a in src]
    assert sorted(dest)==src
    # Match the nth copy of a repeated column with the nth copy of its image.
    q=[src.index(a)+dest[:i].count(a) for i,a in enumerate(dest)]
    qi=[q.index(i) for i in range(13)]
    gs=groups(k)
    prefix=[m for g in gs[:PREFIX[k]] for _,m in g]
    costs={m:n for g in gs for n,m in g}
    orbits={tuple(sorted({m,move(m,q),move(m,qi)})) for m in costs}
    assert len(costs)==sum(map(len,orbits)) and all(m in costs for o in orbits for m in o)
    left=sorted(min((costs[j],j) for j in o) for o in orbits if not set(prefix).intersection(o))
    chosen=[]
    for node,m in left:
        if not chosen or sum(x for x,_ in chosen[-1])+node>650 or len(chosen[-1])>=20:
            chosen.append([])
        chosen[-1].append((node,m))
    return Plan(p,q,qi,prefix,chosen)

def merge(terms):
    if len(terms)==1:
        return terms[0]
    h=len(terms)//2
    return f'(join {merge(terms[:h])} {merge(terms[h:])})'

def orbit(k):
    p,q,qi,prefix,gs=plan(k)
    a=names[k]
    left=[m for g in gs for _,m in g]
    labs=[label(k,i+1) for i in range(PREFIX[k])]
    imports=''.join('import LeapsInBounds.Proofs.Geo.'+m+'\n' for m in
                    ['OrbitCover','MaskLists','Canonical']+labs)
    return imports+f"""
namespace C1584.Geo.CheckAll.Rotation{k}
open LeapsInBounds.Proofs.CoveringDesignSeven (I)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000000
set_option Elab.async false

def p (i : I) : I := ({show(p)} : List I)[i.val]?.getD 0
def q (j : Fin 13) : Fin 13 := ({show(q)} : List (Fin 13))[j.val]?.getD 0
def qi (j : Fin 13) : Fin 13 := ({show(qi)} : List (Fin 13))[j.val]?.getD 0

theorem perm : GoodPerm {k-1} p q qi := by decide +kernel
theorem inv : ∀ j, q (qi j) = j ∧ qi (q j) = j := by decide +kernel
theorem sym : CatalogSym {a} q qi := by decide +kernel

def prefixDone : List Nat := {show(prefix)}
def todo : List Nat := {show(left)}
theorem accounts : covered {k-1} q list{k} (prefixDone ++ todo) = true := by decide +kernel
theorem done : allOK {k-1} {a} prefixDone :=
  {merge(['pass'+m for m in labs])}

theorem conclude (remaining : allOK {k-1} {a} todo) : CatalogOf {k-1} {a} :=
  orbitCover shape{k} stable{k} cover{k} perm inv sym accounts (join done remaining)

#print axioms sym
#print axioms accounts
#print axioms conclude
end C1584.Geo.CheckAll.Rotation{k}
"""

def put(path,data):
    if path.exists():
        if path.read_text()!=data:
            raise ValueError('changed '+str(path))
    else:
        with path.open('x') as f:
            f.write(data)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    for k in ROWS:
        p=plan(k)
        print('Class',k,'retained',len(p.prefix),'additional',sum(map(len,p.groups)),
              'batches',len(p.groups),'nodes',sum(n for g in p.groups for n,_ in g),flush=True)
        if args.write:
            put(G/f'Rotation{k}.lean',orbit(k))
