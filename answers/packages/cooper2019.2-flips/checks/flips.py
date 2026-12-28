#!/usr/bin/env python3
"""Exact finite checks of the flip estimates and pair resampling operators."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, prod


def pair(i, j):
    return (i, j) if i < j else (j, i)


def regular(n, d):
    """Visit each labelled graph by completing vertices from left to right."""
    def visit(i, left, graph):
        if i == n:
            yield graph
            return
        for row in combinations([v for v in range(i+1, n) if left[v]], left[i]):
            residual = list(left)
            for v in row:
                residual[v] -= 1
            if any(k >= n-i-1 for k in residual[i+1:]):
                continue
            yield from visit(i+1, residual, graph.union((i, v) for v in row))

    yield from visit(0, [d]*n, frozenset())


def adjacency(n, g):
    return [{j for j in range(n) if pair(i, j) in g} for i in range(n)]


def switch(g, a, b, c, w, flip=False):
    assert len({a, b, c, w}) == 4
    assert not flip or pair(b, c) in g
    old = {pair(a, b), pair(c, w)}
    new = {pair(a, c), pair(b, w)}
    assert old <= g and not new & g
    return (g - old) | new


def moves(n, g):
    adj = adjacency(n, g)
    for b, c in permutations(range(n), 2):
        for a in adj[b] - adj[c] - {c}:
            for w in adj[c] - adj[b] - {b}:
                yield a, b, c, w


def detach(g, b, t):
    x, y = t
    assert t not in g and {pair(b, x), pair(b, y)} <= g
    return (g - {pair(b, x), pair(b, y)}) | {t}


def attach(h, b, t):
    x, y = t
    g = (h - {t}) | {pair(b, x), pair(b, y)}
    assert detach(g, b, t) == h
    return g


def walk_law(n, d, g):
    adj = adjacency(n, g)
    R = [[0]*n for _ in range(n)]
    total = [[0]*n for _ in range(n)]
    count = 0
    for i, j in g:
        k = len(adj[i] - adj[j] - {j})
        R[i][i] += k
        R[j][j] += k
        R[i][j] = R[j][i] = -k
    for a, b, c, w in moves(n, g):
        if c not in adj[b]:
            continue
        out = switch(g, a, b, c, w, True)
        assert switch(out, w, b, c, a, True) == g
        count += 1
        for i, j in out ^ g:
            total[i][j] += 1 if (i, j) in out else -1
            total[j][i] = total[i][j]
        nxt = adjacency(n, out)
        for i, j in combinations(range(n), 2):
            diff = len(nxt[i] & nxt[j]) - len(adj[i] & adj[j])
            assert abs(diff) <= 2
            row = (nxt[i] ^ adj[i]) & (nxt[j] ^ adj[j])
            assert sum((1 if k in nxt[i] else -1)*(1 if k in nxt[j] else -1)
                       for k in row) <= 0
    assert count == 2 * sum(R[i][j]**2 for i, j in g)
    assert count <= n*d*d*(d-1)
    for i, j in product(range(n), repeat=2):
        assert total[i][j] == -2 * (sum(R[i][k] for k in adj[j] | {j}) +
                                    sum(R[k][j] for k in adj[i] | {i}))


def marks(n, g):
    adj = adjacency(n, g)
    seen = {}
    middle, first = Counter(), Counter()
    for a, b, c, w in moves(n, g):
        if c in adj[b]:
            continue
        end = switch(g, a, b, c, w)
        for x, y in combinations(sorted(adj[b] - {a}), 2):
            t = (x, y)
            if t in g:
                continue
            h = detach(g, b, t)
            assert h == detach(attach(h, b, t), b, t)
            final = switch(h, a, b, c, w)
            assert end == attach(final, b, t)
            W = set(range(n)) - {b} - (adj[b] - {x, y})
            for z in (adj[c] & W) - {w}:
                u = pair(c, z)
                pivot = attach(h, b, u)
                assert switch(pivot, a, b, c, w, True) == attach(final, b, u)
                first[h, b, t, u] += 1
                middle[pivot, a, b, c, w] += 1
            for p, q in ((x, y), (y, x)):
                for r in adj[q] & W - {p}:
                    key = (g, p, b, q, r)
                    witness = (h, b, t, pair(q, r))
                    assert seen.setdefault(key, witness) == witness
                    assert switch(*key, True) == attach(h, b, pair(q, r))
    return first, middle, len(seen)


def dense(n, h):
    g = frozenset(combinations(range(n), 2)) - h
    adj = adjacency(n, h)
    count = 0
    for a, b, c, w in moves(n, h):
        excluded = {a, b, c, w}
        forbidden = excluded.union(*(adj[i] for i in excluded))
        for x, y in h:
            if {x, y} & forbidden:
                continue
            g1 = switch(g, a, x, b, y, True)
            g2 = switch(g1, a, c, x, w, True)
            g3 = switch(g2, b, w, y, x, True)
            assert g3 == switch(g, a, c, b, w)
            count += 1
    assert count > 0

def positive(matrix):
    """Fractional Schur complements, including zero diagonal pivots."""
    N = len(matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(N) for j in range(i))
    for i in range(N):
        diagonal = matrix[i][i]
        assert diagonal >= 0
        if not diagonal:
            assert not any(matrix[i][i:])
            continue
        for j in range(i+1, N):
            ratio = Q(matrix[j][i], diagonal)
            for k in range(i+1, N):
                matrix[j][k] -= ratio * matrix[i][k]


def operators(n, d):
    states = list(regular(n, d))
    N = len(states)
    vertices = list(combinations(range(n), 2))

    def matrix():
        return [[0]*N for _ in states]

    H, W, L, D = (matrix() for _ in range(4))
    index = {g: i for i, g in enumerate(states)}
    assert N == len(index)
    rows = {}
    for i, g in enumerate(states):
        adj = adjacency(n, g)
        for v in vertices:
            x, y = v
            k = len(adj[x] - adj[y] - {y})
            fibre = [j for j, h in enumerate(states)
                     if (v in g) == (v in h) and all(set(v) & set(e) for e in g ^ h)]
            assert len(fibre) * factorial(k)**2 == factorial(2*k)
            row = {j: int(i == j) - Q(1, len(fibre)) for j in fibre}
            rows[i, v] = row
            for j, value in row.items():
                H[i][j] += value
                W[i][j] += k * value
        for h in {switch(g, *m) for m in moves(n, g)}:
            L[i][i] += 1
            L[i][index[h]] -= 1
    for (i, v), row in rows.items():
        for m, a in row.items():
            for w in vertices:
                if set(w) & set(v):
                    continue
                for j, b in rows[m, w].items():
                    D[i][j] += a*b
    for A in D, L:
        positive([[a-b for a, b in zip(row, row2)] for row, row2 in zip(A, W)])
    # Small instances of Short's regular Curveball conjecture.
    positive([[a - (n-1)*(int(i == j) - Q(1, N)) for j, a in enumerate(row)]
              for i, row in enumerate(H)])


def partitions():
    """Check the doubleton marginal and conditional count moments directly."""
    for R in range(1, 6):
        for D in range(3*R//2+1):
            r = R-D
            joint = Counter()
            for missing in product(range(3), repeat=D):
                x = [missing.count(i) for i in range(3)]
                if min(x) + r < 0:
                    continue
                joint[x[1], x[2]] += factorial(3*R-2*D) // prod(factorial(r+i) for i in x)
            assert joint
            for j in {a for a, _ in joint}:
                law = [(k, w) for (a, k), w in joint.items() if a == j]
                assert sum((2*k-D+j)*w for k, w in law) == 0
                assert sum(((2*k-D+j)**2 - 4*D)*w for k, w in law) <= 0


def main():
    partitions()
    for n, d in [(4, 1), (5, 2), (6, 2), (6, 3)]:
        operators(n, d)
    print("Triple count moments and operator tests passed.")
    for n in range(4, 7):
        for d in range(1, n):
            if n*d % 2:
                continue
            for g in regular(n, d):
                walk_law(n, d, g)
    print("Exact drift and codegree tests passed.")
    n, d = 8, 3
    first, middle, changes = Counter(), Counter(), 0
    for i, g in enumerate(regular(n, d)):
        if i % 199:
            continue
        walk_law(n, d, g)
        left, centre, m = marks(n, g)
        first.update(left)
        middle.update(centre)
        changes += m
    assert changes and 0 < max(first.values()) <= 2*d*d
    assert 0 < max(middle.values()) <= n*d*d
    for d in (1, 2, 3):
        dense(16, next(regular(16, d)))
    print("Marked flips and complementary switches passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
