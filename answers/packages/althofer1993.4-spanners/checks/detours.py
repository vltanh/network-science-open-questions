"""Exact small graph checks of detour certificates and cycle savings."""

from fractions import Fraction as F
from itertools import combinations
from random import Random

edges = list(combinations(range(4), 2))
rng = Random(1306)


def distance(weights, H, e):
    x, y = e
    d = [float("inf")]*4
    d[x] = 0
    for _ in range(3):
        for i, j in H:
            d[i] = min(d[i], d[j]+weights[i, j])
            d[j] = min(d[j], d[i]+weights[i, j])
    return d[y]


def spanner(weights, G, H, t):
    return all(distance(weights, H, e) <= t*weights[e] for e in G-H)


def subsets(G):
    for k in range(len(G)+1):
        for H in combinations(G, k):
            yield set(H)


def verify(G, X, t):
    a, b = F(9, 10), F(11, 10)
    Y = {e: X[e]*rng.choice([a, b]) for e in G}
    q, u = t*a/b, t*b/a
    forced = {e for e in G if distance(X, G-{e}, e) > u*X[e]}
    cheap = {e for e in G if X[e] <= 3}
    upper = cheap | {e for e in G if distance(X, cheap-{e}, e) > q*X[e]}
    assert spanner(Y, G, upper, t)
    for H in subsets(G):
        if spanner(Y, G, H, t):
            assert forced <= H


def unit(G):
    weights = {e: 1 for e in G}
    triangles = [set(combinations(T, 2)) for T in combinations(range(4), 3)
                 if set(combinations(T, 2)) <= G]
    savings = max(len(G-H) for H in subsets(G) if spanner(weights, G, H, 2))
    assert savings <= len(triangles)
    if all(not (A & B) for A, B in combinations(triangles, 2)):
        assert savings == len(triangles)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for graph in subsets(edges):
        unit(graph)
        for stretch in (F(1), F(3, 2), F(2), F(5)):
            verify(graph, {e: rng.randint(1, 10) for e in graph}, stretch)
    print("Detour and omission checks passed.")
