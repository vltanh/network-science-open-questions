"""Run with Python 3.11 or later. Every graph edge is undirected and has unit weight."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
from math import ceil, cos, isqrt, pi, sin, sqrt
from random import Random


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def energy(edges, x):
    return sum((x[i] - x[j]) ** 2 for i, j in edges)


def jacobi(edges, shift):
    """Symmetric Jacobi rotations, with residual and orthogonality checks."""
    n = len(shift)
    unit = [[float(i == j) for j in range(n)] for i in range(n)]
    matrix = [[shift[i] * x for x in row] for i, row in enumerate(unit)]
    for i, j in edges:
        matrix[i][i] += 1
        matrix[j][j] += 1
        matrix[i][j] = matrix[j][i] = -1
    original = [row.copy() for row in matrix]
    pairs = list(combinations(range(n), 2))
    for _ in range(100 * n * n):
        i, j = max(pairs, key=lambda p: abs(matrix[p[0]][p[1]]))
        z = matrix[i][j]
        if abs(z) < 1e-12:
            break
        r = (matrix[j][j] - matrix[i][i]) / (2 * z)
        t = (-1 if r < 0 else 1) / (abs(r) + sqrt(1 + r * r))
        c = 1 / sqrt(1 + t * t)
        s = c * t
        for k in range(n):
            x, y = unit[i][k], unit[j][k]
            unit[i][k], unit[j][k] = c * x - s * y, s * x + c * y
            if k not in (i, j):
                x, y = matrix[i][k], matrix[j][k]
                matrix[i][k] = matrix[k][i] = c * x - s * y
                matrix[j][k] = matrix[k][j] = s * x + c * y
        matrix[i][i] -= t * z
        matrix[j][j] += t * z
        matrix[i][j] = matrix[j][i] = 0
    pairs = sorted((matrix[i][i], u) for i, u in enumerate(unit))
    for lam, u in pairs:
        assert abs(dot(u, u) - 1) < 1e-9
        assert all(abs(dot(v, u) - lam * x) < 1e-9
                   for v, x in zip(original, u, strict=True))
    assert all(abs(dot(u, v)) < 1e-9 for u, v in combinations(unit, 2))
    return pairs


def spectral(edges, shift, signs):
    """Compute prefix caps from the chapter's indicator columns directly."""
    n = len(shift)
    assert abs(sum(shift)) < 1e-9 and n % 2 == 0
    m = n // 2
    x = [cos(2 * pi * j / n) for j in range(n)]
    y = [sin(2 * pi * j / n) for j in range(n)]
    eigen = jacobi(edges, shift)
    pair = n * (eigen[0][0] + eigen[1][0]) / 4
    fill, cost, test, mass = 2 * n, 0, 0, 0
    rectangle = [0.0] * n
    for k, (lam, u) in enumerate(eigen, 1):
        p = sum(u)
        first = [sum(u[i] for i in side) for side in signs]
        cap = max((a * a + (p - a) ** 2) / m for a in first)
        assert cap <= 1 + 1e-8
        assert cap / 2 <= max(a * a / m for a in first) + 1e-8
        rectangle = [a + b * b for a, b in zip(rectangle, u, strict=True)]
        assert sum(sorted(rectangle)[-m:]) >= k / 2 - 1e-8
        z = p * p + dot(u, x) ** 2 + dot(u, y) ** 2
        assert z <= n * cap + 1e-8
        mass += z
        test += lam * z / 4
        take = min(fill, n * cap)
        cost += lam * take / 4
        fill -= take
    assert abs(mass - 2 * n) < 1e-8
    assert abs(test - (energy(edges, x) + energy(edges, y)) / 4) < 1e-8
    assert fill < 1e-8 and pair <= cost + 1e-8 and cost <= test + 1e-8
    return eigen[1][0], pair, cost


def clipping(edges, alpha, f):
    """Check the intermediate block estimates with exact arithmetic."""
    n = len(f)
    order = sorted(range(n), key=f.__getitem__)
    total = energy(edges, f)
    for sign, last in [(1, n // 2 + 1), (-1, n - n // 2)]:
        if sign < 0:
            order.reverse()
        values = [None] + [sign * f[i] for i in order]
        start = p = ceil(alpha)
        assert start <= last
        tail = sum((values[start] - values[i]) ** 2 for i in range(1, start))
        assert alpha * tail <= total
        blocks, accumulated = 0, 0
        while p < last:
            h = min(last - p, max(1, isqrt(int(alpha * p))))
            lo, hi = values[p], values[p + h]
            clipped = [min(hi, max(lo, sign * v)) for v in f]
            part = energy(edges, clipped)
            assert p <= n // 2 and h <= p
            assert 4 * part >= alpha * p * (hi - lo) ** 2
            accumulated += part
            blocks += 1
            p += h
        assert accumulated <= total
        assert (blocks - 1) ** 2 * alpha <= 25 * n
        side = sum((values[last] - values[max(i, start)]) ** 2 for i in range(1, last + 1))
        assert side * alpha <= 8 * blocks * total


def small_graph(n, edges, rng):
    alpha = Fraction(n, 4)
    width = n * n
    signs = []
    for k in range(1, n // 2 + 1):
        for side in combinations(range(n), k):
            cut = sum((i in side) != (j in side) for i, j in edges)
            if cut == 0:
                return
            alpha = min(alpha, Fraction(n * cut, 4 * k * (n - k)))
            if k == n // 2:
                signs.append(side)
                width = min(width, cut)
    for f in (list(range(n)), [rng.randrange(5) for _ in range(n)]):
        clipping(edges, alpha, f)
    if n % 2 == 0:
        d = [rng.randrange(-n, n + 1) for _ in range(n)]
        d[-1] -= sum(d)
        for shift in ([0] * n, d):
            lam, pair, row = spectral(edges, shift, signs)
            assert pair <= row + 1e-8 and row <= width + 1e-8
            if not any(shift):
                assert lam >= (n * float(alpha)) ** 1.5 / (196 * n * n) - 1e-8


def example_graphs():
    for n in range(2, 14, 2):
        signs = list(combinations(range(n), n // 2))
        edges = list(pairwise(range(n)))
        lam, _, row = spectral(edges, [0] * n, signs)
        assert n * row <= pi ** 2 + 1e-8
        assert n * lam / 4 >= 1 / (n - 1) - 1e-8
        for a in range(1, n // 2 + 1):
            b = n - a
            edges = [*combinations(range(a), 2), *combinations(range(a, n), 2), (0, a)]
            d = [b * b / n] * a + [-a * b / n] * b
            _, pair, _ = spectral(edges, d, signs)
            assert 4 * pair >= b * (b - a) - 1e-8
            loads = Counter()
            for i, j in combinations(range(n), 2):
                path = [i, j] if j < a or i >= a else list(dict.fromkeys((i, 0, a, j)))
                loads.update(tuple(sorted(e)) for e in pairwise(path))
            assert set(loads) == set(edges)
            assert max(loads.values()) == a * b
    k, n = 4, 16
    edges = [*combinations(range(k), 2), *combinations(range(k, n), 2), (0, k)]
    _, _, row = spectral(edges, [0] * n, list(combinations(range(n), n // 2)))
    assert row >= k * n / 16 - 1e-8


def chain(m):
    t = 1
    while (t + 1) ** 3 <= m:
        t += 1
    s, extra = divmod(m, t)
    size = [t + int(i < extra) for i in range(s)] * 2
    vertices = [(i, label) for i, width in enumerate(size) for label in range(width)]
    assert len(vertices) == 2 * m
    loads = Counter()
    for start, end in combinations(vertices, 2):
        (i, a), (j, b) = start, end
        path = []
        for k in range(i, j + 1):
            label = b if (k - i) % 2 else a
            path.append((k, label if label < size[k] else 0))
        if path[-1] != end:
            path.append(end)
        assert len(set(path)) == len(path)
        for v, w in pairwise(path):
            assert 0 <= w[0] - v[0] <= 1
            loads[tuple(sorted((v, w)))] += 1
    assert max(loads.values()) <= 4 * s * s
    assert sum(c for ((i, _), (j, _)), c in loads.items() if i < s <= j) == m * m
    if not extra:
        assert max(loads.values()) == s * s


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    rng = Random(1984)
    for n in range(2, 9):
        possible = list(combinations(range(n), 2))
        masks = range(1 << len(possible)) if n <= 5 else [rng.getrandbits(len(possible))
                                                          for _ in range(160)]
        for mask in masks:
            small_graph(n, [e for i, e in enumerate(possible) if mask >> i & 1], rng)
        small_graph(n, possible, rng)
    example_graphs()
    for m in [8, 9, 10, 17, 26, 27, 28, 29, 32, 63, 64, 67]:
        chain(m)
    print("Row caps, energies, loads and clipping inequalities passed.")
