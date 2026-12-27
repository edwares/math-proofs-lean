"""Exact reduction and *exploratory* feasibility models for C(14,6,3).

The solver is SciPy/HiGHS, not a certificate verifier. An UNSAT status
is never accepted as a final proof. Satisfying models are checked as
literal block lists. OPB formulas use the same exact integer constraints.
"""
from itertools import combinations
from pathlib import Path
import argparse, json, math, time
from collections import Counter

V = tuple(range(14))
P, Q, A = 0, 1, 2
X = (3,4,5)
B = (6,7,8,9)
C = (10,11,12,13)
BLOCKS = tuple(combinations(V,6))
TRIPLES = tuple(combinations(V,3))
PAIRS = tuple(combinations(V,2))

def anchor(h):
    assert h in (0,1,2)
    u = B[:h] + C[:4-h]
    v = tuple(sorted((set(B)|set(C))-set(u)))
    fixed = ((P,Q,A,*X),(P,Q,*B),(P,Q,*C),(P,A,*u),(P,A,*v))
    return tuple(sorted(tuple(sorted(b)) for b in fixed))

def check_cover(blocks, points=V,k=6,t=3, expected=None):
    blocks=tuple(tuple(sorted(b)) for b in blocks)
    assert (expected is None or len(blocks)==expected)
    assert len(set(blocks))==len(blocks)
    assert all(len(b)==k and len(set(b))==k and set(b)<=set(points) for b in blocks)
    covered={s for b in blocks for s in combinations(b,t)}
    return {"blocks":len(blocks),"covered":len(covered),"required":math.comb(len(points),t),
            "valid":len(covered)==math.comb(len(points),t),
            "uncovered":[list(tup) for tup in combinations(points,t) if tup not in covered]}

def p_link_model(h):
    fixed=anchor(h)
    choices=tuple((P,*s) for s in combinations(X+B+C,5))
    covered={s for b in fixed for s in combinations(b,3) if P in s}
    uncovered=[s for s in TRIPLES if P in s and s not in covered]
    rows=[(tuple(range(len(choices))),5,5,"five additional p-blocks")]
    for t in uncovered:
        rows.append((tuple(i for i,b in enumerate(choices) if set(t)<=set(b)),1,None,f"cover {t}"))
    return fixed,choices,rows

