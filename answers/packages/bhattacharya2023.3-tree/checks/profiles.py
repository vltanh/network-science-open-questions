"""Exact finite tests for rooted pair profiles and distance polynomials."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def witness(k, edges, matrix, weights):
    """Test by counting ordered incidences in successful assignments."""
    q = len(weights)
    assert len(matrix) == q and min(weights) > 0
    pairs = [[0] * q for _ in weights]
    total = 0
    for colors in product(range(q), repeat=k):
        if any(not matrix[colors[i]][colors[j]] for i, j in edges):
            continue
        mass = prod(weights[j] for j in colors)
        total += mass
        counts = [colors.count(j) for j in range(q)]
        for i, j in product(range(q), repeat=2):
            pairs[i][j] += mass * counts[i] * (counts[j] - int(i == j))
    if total == 0 or total == sum(weights)**k:
        return False
    return all(pairs[i][j] * sum(weights)**2 ==
               k * (k-1) * total * weights[i] * weights[j]
               for i, j in product(range(q), repeat=2))


def multipartite(q):
    return [[int(i != j) for j in range(q)] for i in range(q)]


def distance(k, edges, r):
    dist = [[k]*k for _ in range(k)]
    for i in range(k):
        dist[i][i] = 0
    for i, j in edges:
        dist[i][j] = dist[j][i] = 1
    for a, i, j in product(range(k), repeat=3):
        dist[i][j] = min(dist[i][j], dist[i][a] + dist[a][j])
    assert max(map(max, dist)) < k
    return sum(F(-1, r)**dist[i][j] for i, j in combinations(range(k), 2))


def check_double_stars():
    # Fix the center colors. Conditional leaf colors are independent.
    for r in range(1, 18):
        a, b = 2*r, 2*r+3
        k = a+b+2
        edges = [(0, 1)] + [(int(j >= a+2), j) for j in range(2, k)]
        assert distance(k, edges, r) == 0
        q = r+1
        rows = [[int(i == j) for j in range(q)] for i in range(2)]
        for i, m in [(0, a), (1, b)]:
            rows.extend([[F(int(i != j), r) for j in range(q)]] * m)
        same = sum(sum(row[j] for row in rows)**2 -
                   sum(row[j]**2 for row in rows) for j in range(q))
        assert same == F(k*(k-1), q)
        if r == 1:
            assert witness(k, edges, multipartite(q), [1]*q)
            assert not witness(k, edges, multipartite(q), [1, 2])


def check_motifs():
    for k in range(2, 8):
        path = [(i, i+1) for i in range(k-1)]
        star = [(0, i) for i in range(1, k)]
        for q in range(2, 5):
            for edges, expected in [(path, False), (star, k == 2*q)]:
                assert (distance(k, edges, q-1) == 0) == expected
                assert witness(k, edges, multipartite(q), [1]*q) == expected
    for q in range(2, 5):
        for weights in ([1]*q, list(range(1, q+1))):
            assert not witness(4, [(0, 1), (1, 2), (2, 3), (3, 0)],
                               multipartite(q), weights)
            assert not witness(3, [(0, 1), (1, 2), (2, 0)], multipartite(q), weights)


def check_binary_hosts():
    q = 3
    cells = [(i, j) for i in range(q) for j in range(i, q)]
    star = [(0, 1), (0, 2), (0, 3)]
    for bits in product(range(2), repeat=len(cells)):
        m = [[0]*q for _ in range(q)]
        for (i, j), bit in zip(cells, bits):
            m[i][j] = m[j][i] = bit
        for weights in ([1, 1, 1], [1, 2, 3], [2, 1, 1]):
            rows = set(map(tuple, m))
            expected = (len(rows) == 2 and all(not m[i][i] for i in range(q))
                        and all(2*sum(w*x for w, x in zip(weights, row)) == sum(weights)
                                for row in rows))
            assert witness(4, star, m, weights) == expected


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_double_stars()
    check_motifs()
    check_binary_hosts()
    print("Exact profile, binary host and distance tests passed.")
