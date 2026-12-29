"""Exact small-sector spectral and matching tests using only Python's standard library."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def check_products(k):
    identity = tuple(range(k))
    swaps = list(combinations(range(k), 2))
    d = len(swaps)
    counts = Counter()
    for i, j in swaps:
        for a, b in swaps:
            p = list(identity)
            p[i], p[j] = p[j], p[i]
            p[a], p[b] = p[b], p[a]
            counts[tuple(p)] += 1
    assert counts.pop(identity) == d
    assert Counter(counts.values()) == Counter({2: 3 * comb(k, 4), 3: 2 * comb(k, 3)})
    if k >= 3:
        assert 0 <= Fraction((d - 1) * (d - 3), 3 * (d + 1) ** 2 + d**2) < Fraction(1, 4)


def positive_semidefinite(matrix):
    """Use exact Schur complements, including the zero-pivot test."""
    for i, row in enumerate(matrix):
        pivot = row[i]
        assert pivot >= 0
        if not pivot:
            assert not any(row[i:])
            continue
        for other in matrix[i + 1:]:
            if other[i]:
                ratio = Fraction(other[i], pivot)
                for j in range(i, len(row)):
                    other[j] -= ratio * row[j]


def check_graph(n, offsets):
    """Use the cyclic bipartite graph with n sites per class."""
    edges = [(i, n + (i + shift) % n) for i in range(n) for shift in offsets]
    d, m = len(offsets), len(edges)
    neighbors = [set() for _ in range(2 * n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    c = max(len(a & b) for a, b in combinations(neighbors, 2))
    delta = Fraction((d - 1) * (d - c), 3 * (d + 1) ** 2 + d**2) if d >= 3 else 0
    cap = n * (d + 1 - delta)
    left = frozenset(range(n))
    for r in range(1, 2 * n):
        states = [frozenset(x) for x in combinations(range(2 * n), r)]
        idx = {x: i for i, x in enumerate(states)}
        a = [[0] * len(states) for _ in states]
        for i, x in enumerate(states):
            for u in x:
                for v in neighbors[u]:
                    if v not in x:
                        a[i][i] += 1
                        a[i][idx[x ^ {u, v}]] -= 1
        if r == n and d == n:
            vec = [Fraction((-1)**len(x - left), comb(n, len(x - left))) for x in states]
            assert all(sum(q * t for q, t in zip(row, vec)) == cap * vec[i]
                       for i, row in enumerate(a))
        positive_semidefinite([[(cap if i == j else 0) - e for j, e in enumerate(row)]
                               for i, row in enumerate(a)])

    # Enumerate matchings by recording their covered sets.
    counts = Counter({frozenset(): 1})
    for i, j in edges:
        for x, count in list(counts.items()):
            if i not in x and j not in x:
                counts[x | {i, j}] += count
    marked = Counter()
    t = Fraction(1, 2 * d - 1)
    z = gain = 0
    for x, count in counts.items():
        free = [(i, j) for i, j in edges if i not in x and j not in x]
        assert len(free) >= m - (2 * d - 1) * len(x) // 2
        weight = count * t**len(x)
        z += weight
        gain += weight * len(free) * (1 + t)**2
        for i, j in free:
            child = x | {i, j}
            assert counts[child] >= count
            marked[child] += count
    assert all(marked[x] == count * (len(x) // 2) for x, count in counts.items())
    assert gain >= m * (1 + t) * z


if __name__ == "__main__":
    for k in range(2, 14):
        check_products(k)
    for n in range(1, 5):
        for d in range(1, n + 1):
            check_graph(n, range(d))
    print("Transposition products, sector bounds and matching certificates passed.")
