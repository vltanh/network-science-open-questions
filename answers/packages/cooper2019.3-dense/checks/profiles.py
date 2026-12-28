#!/usr/bin/env python3
"""Exact walk counts, transposition layers and likelihood checks."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod


def edge(i, j):
    return (i, j) if i < j else (j, i)


def graphs(n, d):
    """Complete a labelled graph one adjacency row at a time."""
    def visit(i, left, graph):
        if i == n:
            yield graph
            return
        for row in combinations([v for v in range(i+1, n) if left[v]], left[i]):
            residual = list(left)
            for v in row:
                residual[v] -= 1
            if all(r < n-i-1 for r in residual[i+1:]):
                yield from visit(i+1, residual, graph.union((i, v) for v in row))

    yield from visit(0, [d]*n, frozenset())


def adjacent(n, g):
    a = [set() for _ in range(n)]
    for i, j in g:
        a[i].add(j)
        a[j].add(i)
    return a


def walks(n, g):
    """Compare ordered proposals to the complementary matrix drift."""
    pairs = frozenset(combinations(range(n), 2))
    missing = pairs - g
    G, B = adjacent(n, g), adjacent(n, missing)
    d, s = len(G[0]), len(B[0])
    crossing = lambda i, j: (i < n//2) != (j < n//2)
    change, touched, filled, jumps = Counter(), Counter(), Counter(), Counter()
    proposals = 0
    for a in range(n):
        for b in G[a]:
            for c in G[b]:
                for w in G[c]:
                    proposals += 1
                    if len({a, b, c, w}) < 4 or c in G[a] or w in G[b]:
                        continue
                    old = (edge(a, b), edge(c, w))
                    new = (edge(a, c), edge(b, w))
                    assert (sum(crossing(*e) for e in new) - sum(crossing(*e) for e in old)
                            <= 2*crossing(b, c))
                    change.update(old)
                    change.subtract(new)
                    filled.update(new)
                    touched.update((a, b, c, w))
                    if s == 1:
                        jumps[missing.difference(new).union(old)] += 1
    assert proposals == n*d**3
    assert max(touched.values(), default=0) <= 4*d*s*s
    assert max(filled.values(), default=0) <= 4*d*s
    if s == 1:
        assert sum(jumps.values()) == n*d
        assert jumps == Counter({m: 4 for m in rewirings(missing)})
    W = {(i, j): s-len(B[i] & B[j]) for i in range(n) for j in G[i]}

    def lb(i, j):
        return sum(W[i, k]*((j in B[i]) - (j in B[k])) for k in G[i])

    for i, j in pairs:
        assert change[i, j] == -2*(lb(i, j)+lb(j, i))


def rewirings(m):
    for (a, b), (c, w) in combinations(m, 2):
        keep = m - {(a, b), (c, w)}
        yield keep | {edge(a, c), edge(b, w)}
        yield keep | {edge(a, w), edge(b, c)}


def transpose(m, a, b):
    def swap(k):
        return b if k == a else a if k == b else k
    return frozenset(edge(swap(i), swap(j)) for i, j in m)


def layers(n):
    states = list(graphs(n, 1))
    partial = {frozenset(B) for m in states for j in range(n//2+1)
               for B in combinations(m, j)}
    rows = {}
    for m in states:
        row = Counter(transpose(m, *e) for e in combinations(range(n), 2))
        assert row[m] == n//2
        assert row == Counter({m: n//2}) + Counter({h: 2 for h in rewirings(m)})
        rows[m] = row
    for B in partial:
        j = len(B)
        internal = list(rewirings(B))
        lower = [B - {e} for e in B]
        for m, row in rows.items():
            lhs = sum(r for h, r in row.items() if B <= h)
            rhs = ((comb(n-2*j, 2) - j)*(B <= m)
                   + 2*sum(h <= m for h in internal) + 2*sum(h <= m for h in lower))
            assert lhs == rhs
    o = states[0]
    x = {m: len(m & o) for m in states}
    for j in range(n//2+1):
        denominator = prod(n-2*i-1 for i in range(j))
        assert sum(comb(i, j) for i in x.values())*denominator == len(states)*comb(n//2, j)

    # Slowed chain from direct counts on the matching space.
    counts = Counter({o: 1})
    normalizer = sum(2**k for k in x.values())
    d = n-2
    bath = Counter({o: Q(1)})
    p = Q(3, 2*d*d)
    choose = comb(n//2, 2)
    for t in range(5):
        assert sum(counts.values()) == (n*d**3)**t
        density = {m: Q(len(states)*counts[m], (n*d**3)**t) for m in states}
        assert all(density[m] == len(states)*bath[m] for m in states)
        f = lambda k: Q(len(states)*2**k, normalizer)
        dist = sum(max(1-v, 0) for v in density.values())
        assert 2*dist == sum(abs(1-v) for v in density.values())
        approximation = sum(max(1-f(x[m]), 0) for m in states)
        assert abs(dist-approximation) <= sum(abs(v-f(x[m])) for m, v in density.items())
        nxt = Counter()
        for m, r in counts.items():
            nxt[m] += r*(n*d**3 - n*d)
            for h in rewirings(m):
                nxt[h] += 4*r
        counts = nxt
        averaged = Counter()
        for m, r in bath.items():
            averaged[m] += (1-p)*r
            for e, h in combinations(m, 2):
                keep = m - {e, h}
                for pairing in (frozenset((e, h)), *rewirings(frozenset((e, h)))):
                    averaged[keep | pairing] += p*r/(3*choose)
        bath = averaged


def main():
    for n in range(4, 8):
        for d in range(2, n):
            if n*d % 2 == 0:
                for g in graphs(n, d):
                    walks(n, g)
    for n in (4, 6, 8):
        layers(n)
    for n in (8, 10, 20):
        walks(n, frozenset(combinations(range(n), 2)) - next(graphs(n, 1)))
    print("Walk counts, matrix drift, matching layers and likelihood bounds passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
