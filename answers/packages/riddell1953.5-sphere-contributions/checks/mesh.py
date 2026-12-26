"""Small finite cut sums, geometric color masses and spatial grid volumes."""

from collections import Counter
from itertools import combinations, product
from math import comb, pi, prod


def connected(graph, vertices):
    seen = {min(vertices)}
    for _ in vertices:
        seen.update(v for u in tuple(seen) for v in vertices if graph[u][v])
    return seen == vertices


def star(n, edges, mask):
    graph = [[False]*n for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if mask & (1 << i):
            graph[u][v] = graph[v][u] = True
    return all(connected(graph, set(range(n)) - {i}) for i in range(n))


def cut_weights(n, edges):
    family = set()
    for i in range(n+1):
        labels = set(range(n)) - {i}
        for k in range(1, len(labels)):
            for subset in combinations(labels, k):
                a, b = set(subset), labels - set(subset)
                family.add(sum(1 << j for j, (u, v) in enumerate(edges)
                               if u in a and v in b or v in a and u in b))
    weights = Counter({0: 1})
    for cut in family:
        for union, w in list(weights.items()):
            weights[union | cut] -= w
    return weights


def subset_transform(values):
    bit = 1
    while bit < len(values):
        for i in range(len(values)):
            if i & bit:
                values[i] += values[i ^ bit]
        bit <<= 1


def check_cuts(n, edges):
    count = 1 << len(edges)
    stars = [star(n, edges, mask) for mask in range(count)]
    weights = cut_weights(n, edges)
    for m in range(n, len(edges)+1):
        totals = [int(ok and mask.bit_count() == m) for mask, ok in enumerate(stars)]
        subset_transform(totals)
        for mask, expected in enumerate(totals):
            actual = sum(w * comb((mask & ~u).bit_count(), m) for u, w in weights.items())
            assert actual == expected


def check_colors(n, edges, t):
    """q=(t-1)/t. Scale all palette masses by t^(n+1)."""
    weights = [(t-1)**i * t**(n-i) for i in range(n)] + [(t-1)**n]*t
    scale = t**(n+1)
    assert sum(weights) == scale
    count = 1 << len(edges)
    conflicts = [0]*count
    for colors in product(range(n+t), repeat=n):
        mask = sum(1 << i for i, (u, v) in enumerate(edges) if colors[u] == colors[v])
        conflicts[mask] += prod(weights[c] for c in colors)
    subset_transform(conflicts)
    for mask in range(count):
        mass = conflicts[mask ^ (count-1)]
        k = mask.bit_count()
        assert mass*t**k >= scale**n * (t-1)**k


def check_grid(radius):
    """The triangle integral equals the mean volume of a two-ball intersection."""
    points = [(x, y, z) for x, y, z in product(range(1-radius, radius), repeat=3)
              if x*x+y*y+z*z < radius*radius]
    pairs = sum((x-r)**2+(y-s)**2+(z-t)**2 < radius*radius
                for x, y, z in points for r, s, t in points)
    estimate = pairs / (radius**6 * (4*pi/3)**2)
    true_value = 15/32
    assert (1-2/radius)**6 <= estimate / true_value <= (1+2/radius)**6
    assert abs(estimate / true_value - 1) < 1/radius


if __name__ == "__main__":
    for n in (3, 4, 5):
        edges = list(combinations(range(n), 2))
        check_cuts(n, edges)
        for t in (2, 3, 4):
            check_colors(n, edges, t)
    for r in (5, 6, 8):
        check_grid(r)
    print("Cut count, finite palette and spatial grid checks passed.")
