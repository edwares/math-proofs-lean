"""Independent count of legal prefixes visited by Scan, with or without the Fano mask."""
from functools import lru_cache
from itertools import combinations
from statistics import median_high

A = (7, 7, 25, 25, 42, 42, 52, 76, 77, 82, 97, 114, 116)
w = int.bit_count
all_columns = (1 << 256) - 1


def build(fn):
    return sum(1 << i for i in range(256) if fn(i))


rows = [build(lambda b: b >> r & 1) for r in range(8)]


@lru_cache(None)
def odd(q, bit):
    return build(lambda b: (w(b & q) + bit) % 2)


@lru_cache(None)
def eq(q, z):
    return build(lambda b: w(b & q) + z == 3)


@lru_cache(None)
def hit(q):
    return build(lambda b: b & q)


@lru_cache(None)
def tie(t):
    return build(lambda b: not b & t & ~(b << 1))


@lru_cache(None)
def domain(a, low, rem):
    if low:
        return build(lambda b: w(a) + w(b) == 7)
    return build(lambda b: 8 <= w(a) + w(b) <= 8 + rem)


def count(lows, prune, A=A, accept=None):
    high = sorted((i for i in range(13) if i not in lows), key=lambda i: -w(A[i]))
    n = len(lows)
    common = [A[i] for i in lows + tuple(high)]
    domains = [domain(a, i < n, n - 6) for i, a in enumerate(common)]
    counts = [0] * 14

    def visit(private, tied, load, future, budget):
        k = len(private)
        counts[k] += 1
        if k == 13:
            if accept is not None:
                accept(lows + tuple(high), private)
            return
        a = common[k]
        options = future[0] & tie(tied)
        while options:
            p = options.bit_length() - 1
            options ^= 1 << p
            rem = budget - (w(a) + w(p) - (7 if k < n else 8))
            room = all_columns
            used = tuple(q + (p >> r & 1) for r, q in enumerate(load))
            for r, q in enumerate(used):
                if q == 7:
                    room &= all_columns ^ rows[r]
                elif q + 12 - k == 7:
                    room &= rows[r]
            refined = []
            for i, d in enumerate(future[1:], k + 1):
                c = common[i]
                v = d & room & domain(c, i < n, rem)
                z = eq(p, w(a & c))
                if i < n:
                    v &= z
                for j, h in enumerate(private):
                    f = common[j] & a & c
                    if not f:
                        v &= hit(h & p)
                    if prune and k < n:
                        v &= (all_columns ^ (z | eq(h, w(common[j] & c)))) | odd(h & p, w(f) % 2)
                if not v:
                    break
                refined.append(v)
            else:
                visit(private + (p,), tied & ~(p ^ (p << 1)), used, refined, rem)

    visit((), 254, (0,) * 8, domains, n - 6)
    return counts


if __name__ == '__main__':
    lowable = [i for i, a in enumerate(A) if w(a) == 3]
    patterns = [p for n in range(6, 11) for p in combinations(lowable, n)]
    base = [count(p, False) for p in patterns]
    pruned = [count(p, True) for p in patterns]
    assert [c[-1] for c in base] == [c[-1] for c in pruned]
    print(len(patterns), "patterns,", sum(c[-1] for c in base), "leaves")
    sample = patterns.index((1, 2, 4, 6, 7, 9))
    assert sum(pruned[sample]) == median_high(map(sum, pruned))
    for name, runs in [('baseline', base), ('traceMask', pruned)]:
        print(name, sum(map(sum, runs)), "nodes,", sum(runs[sample]), "sample nodes,", runs[sample][-1], "sample leaves")
