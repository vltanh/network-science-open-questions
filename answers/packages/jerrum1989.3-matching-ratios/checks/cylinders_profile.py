"""Finite tests of the search geometry on product graphs."""

from fractions import Fraction
from itertools import permutations
from math import ceil

from cylinders import bits, connected_types


def profile(m, edges):
    full = (1 << m) - 1
    jmax = (m - 1).bit_length()
    p = [Fraction(1)] * (jmax + 1)
    for v in range(1, full):
        size = v.bit_count()
        if size > m // 2:
            continue
        cut = sum((e & v).bit_count() == 1 for e in edges)
        j = (size - 1).bit_length()
        p[j] = max(p[j], Fraction(size, cut))
    for j in range(jmax):
        p[j + 1] = max(p[j + 1], p[j])
    return p


def rectangle(m, edges, ell):
    horiz = [e << (m * k) for k in range(ell) for e in edges]
    vert = [(1 + (1 << m)) << i for i in range(m * (ell - 1))]
    return horiz + vert


def product_bound(m, edges, ell):
    p = profile(m, edges)
    h = ceil(sum(p))

    def b(x):
        j = (ceil(Fraction(2 * x, ell)) - 1).bit_length()
        first = p[min(j, len(p) - 1)]
        return first + min(cost + Fraction(x, 1 << i) for i, cost in enumerate(p))

    total = 0
    t = 1
    while t <= 4 * m * ell:
        total += b(t)
        assert total <= 32 * (h + Fraction(t, m))
        t *= 2
    if m * ell > 14:
        return
    graph = rectangle(m, edges, ell)
    ratios = [b(x) for x in range(1, m * ell // 2 + 1)]
    for v in range(1, 1 << (m * ell)):
        x = v.bit_count()
        if x <= m * ell // 2:
            cut = sum((e & v).bit_count() == 1 for e in graph)
            assert Fraction(x, cut) <= 16 * ratios[x - 1]


def contractions(m, black, edges, ell, odd):
    """Check both directions on every edge of the contracted product with leaves."""
    pairs = [(i, i + m) for i in range(2 * m * ell) if i // m % 2 == 0]
    n = len(pairs)
    reach_edges = rectangle(m, edges, ell)
    if odd:
        left = list(bits(black))
        right = list(bits(black ^ ((1 << m) - 1)))
        if len(left) != len(right):
            return
        matching = next(
            (z for z in permutations(right) if all(i | j in edges for i, j in zip(left, z))),
            None,
        )
        if not matching:
            return
        for x, y in zip(left, matching):
            i, j = x.bit_length() - 1, y.bit_length() - 1
            pairs.append((2 * m * ell + i, 2 * m * ell + j))
            reach_edges.append((1 << (len(pairs) - 1)) | (x << (n - m)))
    color = [((black >> (i % m)) & 1) ^ ((i // m) % 2) for i in range(2 * len(pairs))]
    cell = {}
    arcs = [set() for _ in pairs]
    for k, (i, j) in enumerate(pairs):
        assert color[i] != color[j]
        cell[i] = cell[j] = k
    for e in rectangle(m, edges, 2 * ell + int(odd)):
        x, y = (w.bit_length() - 1 for w in bits(e))
        assert color[x] != color[y]
        if not color[x]:
            x, y = y, x
        arcs[cell[x]].add(cell[y])
    assert all(i in row for i, row in enumerate(arcs))
    for e in reach_edges:
        x, y = (w.bit_length() - 1 for w in bits(e))
        for a, b in ((x, y), (y, x)):
            assert any(b in arcs[z] for w in arcs[a] for z in arcs[w])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    for m in range(2, 7):
        for black, graph in connected_types(m):
            for ell in (1, 2, 3, 7, 20, 1024):
                product_bound(m, graph, ell)
                if ell <= 7:
                    for odd in (False, True):
                        contractions(m, black, graph, ell, odd)
    print("Product profile checks passed.")
