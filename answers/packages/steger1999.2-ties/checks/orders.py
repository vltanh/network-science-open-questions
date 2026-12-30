"""Exact probabilities from point pairings, target orders and the positive expansion."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial, prod


def cycles(*sizes):
    edges = []
    for size in sizes:
        start = len(edges)
        edges.extend((start+i, start+(i+1) % size) for i in range(size))
    return tuple(sorted(tuple(sorted(e)) for e in edges))


def direct():
    """Run a complete attempt on distinct points, without a prescribed target."""
    states = {(frozenset(range(12)), frozenset()): Q(1)}
    fail = Q(0)
    for _ in range(6):
        future = defaultdict(Q)
        for (free, graph), p in states.items():
            choices = [(i, j) for i, j in combinations(sorted(free), 2)
                       if i//2 != j//2 and (i//2, j//2) not in graph]
            if not choices:
                fail += p
                continue
            for i, j in choices:
                future[free - {i, j}, graph | {(i//2, j//2)}] += p/len(choices)
        states = future
    assert all(not free for free, _ in states)
    assert fail == Q(11, 65) and fail + sum(states.values()) == 1
    for (_, graph), p in states.items():
        triangle = any(set(combinations(s, 2)) <= graph
                       for s in combinations(range(6), 3))
        assert p == (Q(298, 24375) if triangle else Q(1727, 146250))
    return {g: p for (_, g), p in states.items()}


def exact(edges):
    """Compare transition probabilities with the mean weight of an order."""
    n = max(map(max, edges)) + 1
    m = len(edges)
    d = 2*m//n
    assert len(set(edges)) == m and all(u < v for u, v in edges)
    star = [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(n)]
    assert all(s.bit_count() == d for s in star)
    mass, z = [Q(1)], [Q(1)]
    for mask in range(1, 1 << m):
        t = mask.bit_count()
        r = [(mask & s).bit_count() for s in star]
        total = t*(2*t-1)
        placed = {e for i, e in enumerate(edges) if not (mask >> i & 1)}
        avail = sum(r[u]*r[v] for u, v in combinations(range(n), 2)
                    if (u, v) not in placed)
        assert avail >= t
        assert avail == total - sum(x*(x-1)//2 for x in r) - sum(
            r[u]*r[v] for u, v in placed)
        mass.append(sum(r[u]*r[v]*mass[mask ^ (1 << i)]
                        for i, (u, v) in enumerate(edges) if mask >> i & 1)/avail)
        z.append(sum(z[mask ^ (1 << i)] for i in range(m) if mask >> i & 1)
                 * Q(total, t*avail))
    assert mass[-1] == z[-1]*Q(factorial(m)*2**m*factorial(d)**n, factorial(2*m))
    return mass[-1]


def letter_mass(edges):
    """Sum over orders with two orientations per interaction."""
    m = len(edges)
    letters = []
    for i, j in permutations(range(m), 2):
        if set(edges[i]) & set(edges[j]):
            letters.append((i, None, j))
        for k, (u, v) in enumerate(edges):
            if k in (i, j):
                continue
            if (u in edges[i] and v in edges[j]) or (v in edges[i] and u in edges[j]):
                letters.append((i, k, j))
    total = Q(0)
    for order in permutations(range(m)):
        weight = Q(1)
        remaining = set()
        for t, e in enumerate(order, 1):
            remaining.add(e)
            count = sum(i in remaining and j in remaining and k not in remaining
                        for i, k, j in letters)
            b = t*(2*t-1)
            assert count % 2 == 0 and count <= 2*(b-t)
            weight *= Q(2*b, 2*b-count)
        total += weight
    n = max(map(max, edges))+1
    return total*factorial(2*m//n)**n/prod(t*(2*t-1) for t in range(1, m+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    d = direct()
    for graph, ratio in [(cycles(6), Q(1727, 121500)), (cycles(3, 3), Q(149, 10125))]:
        value = d[frozenset(graph)]
        assert exact(graph) == value == letter_mass(graph)
        assert value/sum(d.values()) == ratio
        print(graph, "single attempt", value, "with restarts", ratio)
    for graph in (cycles(3), cycles(4), tuple(combinations(range(4), 2)), ((0, 1), (2, 3))):
        assert exact(graph) == letter_mass(graph)
    for n in range(8, 16):
        whole = exact(cycles(n))
        for k in (4, 6):
            if 2*k <= n:
                assert exact(cycles(k, n-k)) > whole
    print("Direct attempts, rank weights and cycle comparisons passed.")
