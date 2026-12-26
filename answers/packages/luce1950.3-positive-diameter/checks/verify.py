"""Check positive diameters, canonical classes, the arc spectrum and size formulas."""

from collections import defaultdict
from math import ceil, comb

from dense import (
    candidates,
    canonical,
    classes,
    complete,
    cores,
    count,
    diameter,
    first_deficit,
    omit,
    polynomial,
    realize,
    representatives,
    upper,
)


def size(g):
    return sum(row.bit_count() for row in g)


def matrix_diameter(graph):
    """Successive Boolean products, keeping the diagonal initially empty."""
    m = len(graph)
    target = (1 << m) - 1
    reach = list(graph)
    for t in range(1, m + 1):
        if all(row == target for row in reach):
            return t
        prev = reach[:]
        for i, arcs in enumerate(graph):
            if prev[i] == target:
                continue
            for j in range(m):
                if arcs >> j & 1:
                    reach[i] |= prev[j]
            if reach[i] == prev[i]:
                return None
    return None


def direct(m):
    # Relabel by nondecreasing outdegree. A strong graph of order >= 2 has no sinks.
    rows = [sorted((mask for mask in range(1, 1 << m) if not mask >> v & 1),
                   key=int.bit_count) for v in range(m)]

    def visit(graph, minimum):
        if len(graph) == m:
            yield tuple(graph)
        else:
            for row in rows[len(graph)]:
                if row.bit_count() >= minimum:
                    yield from visit(graph + [row], row.bit_count())

    return visit([], 1)


def exhaustive(m):
    classes_by_size = defaultdict(set)
    for graph in direct(m):
        n = matrix_diameter(graph)
        if n is None:
            continue
        assert n == diameter(graph)
        p = size(graph)
        code = canonical(graph)
        assert canonical(realize(*code)) == code
        classes_by_size[n, p].add(code)
    for n in range(2, m + 1):
        top = upper(m, n)
        actual = sorted(p for h, p in classes_by_size if h == n)
        assert actual == list(range(min(actual), top + 1))
        best = min(p for h, p in classes_by_size if h <= n)
        assert actual[0] == best
        for p in range(m, top + 1):
            assert classes(m, n, top - p) == classes_by_size.get((n, p), set()), (m, n, p)


def capped(code, d):
    weights, rows = code
    return canonical(realize([min(d + 2, a) for a in weights], rows))


def sharpen(n, d):
    c = d + 2
    full, levels = complete((c + d, c + d) + (1,) * (n - 3))
    match = zip((x for x, i in enumerate(levels) if i == 2),
                (x for x, i in enumerate(levels) if i == 1))
    g = omit(full, list(match)[:d])
    m = len(g)
    assert m == n + 4 * d + 3 and diameter(g) == n and size(g) == upper(m, n) - d
    neighborhoods = defaultdict(int)
    for x, row in enumerate(g):
        incoming = sum(1 << y for y, out in enumerate(g) if out >> x & 1)
        neighborhoods[row | (1 << x), incoming | (1 << x)] += 1
    sizes = list(neighborhoods.values())
    assert max(sizes) == c and sizes.count(c) == 2
    for k in (0, 1):
        full, levels = complete((d + k + 1,) + (1,) * (n - 2))
        g = omit(full, [(x, levels.index(2)) for x in range(1, d + k + 1)])
        # The root joins the class of the vertices missing their forward arc.
        assert max(canonical(g)[0]) == d + k + 1
        assert diameter(g) == n and size(g) == upper(len(g), n) - d - k


def check_cores(n, d):
    c = d + 2
    upper_order = n + 4 * d + 3
    known = set(cores(n, d))
    for (order, k), value in polynomial(n, d).items():
        assert value and 0 <= k <= 2 and order <= upper_order + k - 2
    for m in range(n + 1, upper_order + 3):
        expected = set()
        for graph, ok in candidates(m, n, d):
            assert ok == (diameter(graph) == n)
            if not ok:
                continue
            code = canonical(graph)
            expected.add(code)
            sizes, quotient = code
            large = [i for i, a in enumerate(sizes) if a >= c]
            if len(large) == 2:
                x, y = (quotient[i] | (1 << i) for i in large)
                assert x != y and (x | y) in (x, y)
            assert capped(code, d) in known
        predicted = first_deficit(m, n) if d else (
            2 * m - 5 if n == 3 else 1 + (n - 2) * (m - n - 1)
        )
        assert count(m, n, d) == len(expected) == predicted, (m, n, d)
        reps = list(representatives(m, n, d))
        assert len(reps) == predicted and set(map(canonical, reps)) == expected
    for m in (upper_order + 3, 100):
        value = count(m, n, d)
        assert count(m + 2, n, d) - count(m + 1, n, d) == count(m + 1, n, d) - value
        if d:
            assert value == first_deficit(m, n)


def second_deficit():
    # Coefficients of (1-z)^2 times the series, indexed by order minus n+1.
    table = {
        3: (20, 92, 32, -1),
        4: (59, 174, 109, -2, -2),
        5: (109, 450, 255, -45, 7, 4),
        6: (210, 1034, 496, -169, 45, 12),
    }
    for n, expected in table.items():
        numerator = defaultdict(int)
        for (h, k), value in polynomial(n, 2).items():
            assert 0 <= k <= 2 and h <= n + 9 + k
            for i in range(3 - k):
                numerator[h - n - 1 + i] += value * (-1) ** i * comb(2 - k, i)
        assert all(numerator[i] == x for i, x in enumerate(expected))
        assert all(v == 0 for i, v in numerator.items() if i >= len(expected))
        # Compare at an order beyond the largest possible core.
        m = n + 12
        assert count(m, n, 2) == len(classes(m, n, 2))


def flower(parts):
    graph = [0] * (sum(parts) + 1)
    start = 1
    for a in parts:
        graph[0] |= 1 << start
        for i in range(start, start + a - 1):
            graph[i] = 1 << (i + 1)
        graph[start + a - 1] = 1
        start += a
    return tuple(graph)


def spectrum(m, n):
    k, parity = divmod(n, 2)
    e = m - n - 1
    threshold = m - 1 + ceil((m - 1 - parity) / k)
    assert threshold == m + 1 + ceil(e / k)
    assert (n - 1) * (threshold - m) < 2 * (m - 1)
    for p in range(threshold, 2 * m - n + 1):
        extra = p - m - 1
        sizes = [k + parity, k]
        if extra:
            per, left = divmod(e, extra)
            sizes.extend(per + (i < left) for i in range(extra))
        g = flower(sizes)
        assert len(g) == m and size(g) == p and diameter(g) == n
    full, _ = complete((1,) * (n - 2) + (m - n,))
    root = n - 1
    sparse = tuple(1 << (i + 1) if i < root else 1 << root for i in range(m))
    g = list(sparse)
    g[root] = 1 | sum(1 << j for j in range(n, m))
    assert size(g) == 2 * m - n and diameter(g) == n
    for i, row in enumerate(full):
        assert g[i] & row == g[i]
        g[i] = row
        assert diameter(g) == n
    assert size(g) == upper(m, n)


if __name__ == "__main__":
    for m in range(2, 6):
        exhaustive(m)
    for n in range(3, 9):
        for d in (0, 1):
            check_cores(n, d)
        for d in range(7):
            sharpen(n, d)
    for m in range(4, 24):
        for n in range(3, m):
            spectrum(m, n)
    second_deficit()
    print("Positive diameters, representatives, cores and arc spectra agree.")
