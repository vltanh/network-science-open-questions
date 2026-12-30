"""Exact tests for cycle conditioning in labelled pairing and simple graph models."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, log, prod


def pairs(vertices):
    if not vertices:
        yield ()
        return
    for i in range(1, len(vertices)):
        for rest in pairs(vertices[1:i] + vertices[i + 1:]):
            yield ((vertices[0], vertices[i]),) + rest


def wick(t):
    return 0 if t < 0 or t % 2 else prod(range(1, t, 2))


def gaussian_power(poly, n):
    """Integrate the nth power of a homogeneous polynomial by Wick's formula."""
    p = Counter({(0,) * len(next(iter(poly))): 1})
    for _ in range(n):
        nxt = Counter()
        for x, a in p.items():
            for y, b in poly.items():
                nxt[tuple(i + j for i, j in zip(x, y))] += a * b
        p = nxt
    return sum(a * prod(map(wick, x)) for x, a in p.items())


def polynomials(q, d, F):
    words = {x: F(x) for x in product(range(q), repeat=d) if F(x)}
    single, double = Counter(), Counter()
    for x, a in words.items():
        single[tuple(x.count(i) for i in range(q))] += a
        for y, b in words.items():
            z = tuple(i * q + j for i, j in zip(x, y))
            double[tuple(z.count(i) for i in range(q * q))] += a * b
    return single, double


def assignments(edges, n, q, F):
    for colours in product(range(q), repeat=len(edges)):
        sites = [[] for _ in range(n)]
        for (i, j), c in zip(edges, colours):
            sites[i].append(c)
            sites[j].append(c)
        value = prod(F(tuple(s)) for s in sites)
        if value:
            yield colours, value


def connected(n, edges):
    seen = {0}
    for _ in range(n):
        for i, j in edges:
            if i in seen or j in seen:
                seen.update((i, j))
    return len(seen) == n


def hamilton_completions(m):
    return 2 ** (m - 1) * factorial(m - 1)


def two_hamilton(n, d):
    """Total ordered Hamilton pairs, first exposing their common edges."""
    total = 0
    ways = [comb(d, 2) * comb(2, i) * comb(d - 2, 2 - i) for i in range(3)]
    for types in product(range(3), repeat=n):
        b, c = types.count(2), types.count(1)
        if c % 2:
            continue
        count = prod(ways[i] for i in types)
        m = n - b - c // 2
        other = wick((d - 4) * n + 2 * b + c)
        if not m:
            total += count * other * hamilton_completions(n)
            continue
        forests = wick(c) * prod(c + 2 * i for i in range(b))
        total += count * other * forests * hamilton_completions(m) ** 2
    return total


def direct(n, d, q, F, graphs):
    u, v = polynomials(q, d, F)
    first = second = ham = 0
    for edges, mult in graphs.items():
        a = b = 0
        for assignment, weight in assignments(edges, n, q, F):
            a += weight
            if q == 2 and sum(assignment) == n:
                red = [e for e, c in zip(edges, assignment) if c]
                b += weight * connected(n, red)
        first += mult * a
        second += mult * a * a
        ham += mult * b * b
    assert gaussian_power(u, n) == first
    assert gaussian_power(v, n) == second
    return first, second, ham


def local():
    for n, d in ((4, 3), (3, 4)):
        graphs = Counter(tuple(sorted((a // d, b // d) for a, b in p))
                         for p in pairs(tuple(range(n * d))))
        assert sum(graphs.values()) == wick(n * d)
        for r in range(1, d):
            total = direct(n, d, 2, lambda s: int(sum(s) == r), graphs)
            if r == 2:
                assert total[2] == two_hamilton(n, d)
            print("order, degree, factor, sums Y and Y^2", n, d, r, *total[:2])
        if d == 3:
            total = direct(n, d, 3, lambda s: int(len(set(s)) == d), graphs)
            print("proper edge colourings", *total[:2])
            for t in (5, 7):
                total = direct(n, d, 2, lambda s: t if len(set(s)) == 1 else 1, graphs)
                print("binary weight", t, *total[:2])


def cut_test():
    n = 6
    candidate_edges = list(combinations(range(n), 2))
    partitions = list(pairs(tuple(range(n))))

    def cross(e):
        return (e[0] < n // 2) != (e[1] < n // 2)

    sample = []
    for graph in combinations(candidate_edges, 9):
        if any(sum(i in e for e in graph) != 3 for i in range(n)):
            continue
        marked = sum(all(e in graph for e in m) and sum(map(cross, m)) > n / 4
                     for m in partitions)
        sample.append((sum(map(cross, graph)), marked))
    mean = Q(sum(y for x, y in sample), len(sample))
    variance = Q(sum((y - mean) ** 2 for x, y in sample), len(sample))
    centred = [(x - Q(27, 5), y) for x, y in sample]
    assert sum(x for x, y in centred) == 0
    lower = sum(x * y for x, y in centred) ** 2 / sum(
        x * x for x, y in centred) / len(sample)
    assert 0 < lower <= variance
    print("marked mean, variance, projection bound", mean, variance, lower)


def spectral():
    for r in range(2, 8):
        a = [-1 / r, 0, 1 / r]
        b = [1 / r, -1 / (2 * r)]
        determinant = prod(1 - r * x * y for x in a for y in b)
        expansion = sum(r**k / (2 * k) * sum(x**k for x in a)
                        * sum(y**k for y in b) for k in range(1, 70))
        assert abs(-log(determinant) / 2 - expansion) < 1e-12
        h = sum(((-1)**k - 1)**2 / (r**k * 2 * k) for k in range(1, 70))
        assert abs(log((r + 1) / (r - 1)) - h) < 1e-12


if __name__ == "__main__":
    local()
    cut_test()
    spectral()
