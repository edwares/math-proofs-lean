"""Generate an existence-complete second-root partition frontier.

Each second-root candidate contains a distinct degree-three pair q,b,
with q also minimum. The h=0 local obstruction applies at q as at p.
Normalize candidates under explicit relabelings preserving the first
five blocks and distinguished labels p,q,a. Store one transport per
candidate so the orbit coverage can be checked independently.
"""
from campaign import V,P,Q,A,X,B,C,anchor
from itertools import combinations,permutations,product
import json
from pathlib import Path

def automorphisms(h):
    U=set(B[:h]+C[:4-h]);W=set(B+C)-U
    cells={(i,j):sorted(set(b)&s) for i,b in enumerate((B,C)) for j,s in enumerate((U,W))}
    for i,j in product((0,1),repeat=2):
        image={c:(c[0]^i,c[1]^j) for c in cells}
        if any(len(cells[c])!=len(cells[d]) for c,d in image.items()):continue
        for parts in product(permutations(X),*(permutations(cells[image[c]]) for c in cells)):
            pi=list(V)
            for lhs,rhs in zip((X,*[cells[c] for c in cells]),parts):
                for x,y in zip(lhs,rhs):pi[x]=y
            yield tuple(pi)

def candidates():
    groups=((A,*X),B,C)
    for b in V:
        if b in (P,Q):continue
        g1,g2=[g for g in groups if b not in g]
        rem=set(g1+g2)
        for u in combinations(sorted(rem),4):
            if min(len(set(u)&set(g1)),4-len(set(u)&set(g1)))==0:continue
            v=tuple(sorted(rem-set(u)))
            if u<v:yield (b,u,v)

def action(x,pi):
    b,u,v=x
    return (pi[b],*sorted([tuple(sorted(pi[i] for i in u)),tuple(sorted(pi[i] for i in v))]))

def compute(h):
    G=tuple(automorphisms(h))
    seed=anchor(h)
    assert all(tuple(sorted(tuple(sorted(pi[v] for v in b)) for b in seed))==seed for pi in G)
    remaining=set(candidates());all_count=len(remaining)
    records=[]
    while remaining:
        rep=min(remaining)
        members={}
        for pi in G:
            members.setdefault(action(rep,pi),pi)
        assert set(members)<=remaining
        b,u,v=rep
        fixed=tuple(sorted(seed+(tuple(sorted((Q,b,*u))),tuple(sorted((Q,b,*v))))))
        assert len(set(fixed))==7
        records.append({"representative":rep,"fixed":fixed,
            "members":[{"candidate":m,"transport":pi} for m,pi in sorted(members.items())]})
        remaining-=set(members)
    return {"first_root_case":h,"symmetry_group_size":len(G),
            "unreduced_second_root_candidates":all_count,"orbits":len(records),
            "records":records}

if __name__=="__main__":
    out={"status":"CANDIDATE_FRONTIER","claim":"existence-complete, not a feasibility certificate",
        "cases":[compute(h) for h in (1,2)]}
    print(json.dumps(out,indent=2))
