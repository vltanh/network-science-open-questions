"""Compare heart formulas and extremal descriptions with labeled digraphs."""

from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

from hearts import (
    canonical, compress, distances, expand, failures, graph, hearts, large_cutoff_example,
    legal, long_example, metric, minimum, positive_diameter, qualifies, representatives, truncate,
)


def check_heart(k, links):
    assert legal(links)
    r = len(links) - k
    rows = expand(k, links)
    m = len(rows)
    p = sum(map(len, rows))
    assert p - m == r
    d = positive_diameter(rows)
    assert metric(k, links) == d
    assert qualifies(k, links) == (d <= m - r)
    capped = truncate(k, links)
    clipped = expand(k, capped)
    assert qualifies(k, links) == (positive_diameter(clipped) <= len(clipped) - r)
    for s in {0, 1, r - 1, r, r + 2, max(0, m - d)}:
        assert qualifies(k, links, s) == (d <= m - s)
        assert qualifies(k, links, s, exact=True) == (d == m - s)
        cap = truncate(k, links, s)
        assert min(m - d, s) == min(s, sum(w for _, _, w in cap) - r - metric(k, cap))
    if all(w >= 2 for _, _, w in links):
        assert d <= p - (r - 1) * min(w for _, _, w in links) - 2
    return d


def check_templates():
    rnd = Random(1729)
    for r in (1, 2):
        for k, pairs in hearts(r):
            for w in product(range(1, r + 2), repeat=len(pairs)):
                links = tuple((x, y, w[i]) for i, (x, y) in enumerate(pairs))
                if not legal(links):
                    continue
                check_heart(k, links)
                raised = tuple((x, y, t if t == 1 else t + rnd.randrange(5))
                               for x, y, t in links)
                check_heart(k, raised)
                if qualifies(k, links):
                    assert qualifies(k, raised)


def check_sharpness():
    for r in range(1, 14):
        images = set()
        for long in (r, r + 1):
            k, links = large_cutoff_example(r, long)
            d = check_heart(k, links)
            m = len(expand(k, links))
            assert m == (4 if r == 1 else 3 * r)
            assert d == m - long + 1
            images.add((k, tuple((u, v, min(r, w)) for u, v, w in links)))
            assert qualifies(k, links, r - 1, exact=True) == (long == r)
            assert qualifies(k, links) == (long == r + 1)
            assert compress(expand(k, links)) == (k, tuple(sorted(links)))
        assert len(images) == 1
        for a in (2, 3, 5):
            k, links = long_example(r, a)
            assert check_heart(k, links) == 3 * a - 2
        if r >= 2:
            k, links = failures(r, [2 + i % 3 for i in range(2 * r + 1)])
            assert check_heart(k, links) == len(expand(k, links)) - 1
            assert not qualifies(k, links)
            assert compress(expand(k, links)) == (k, tuple(sorted(links)))

    petals = [(0, 1), (1, 2), (2, 3), (3, 0),
              (0, 4), (4, 5), (5, 0), (0, 6), (6, 7), (7, 0)]
    assert distances(graph(8, petals))[1][5] == 5
    unit = graph(8, petals + [(5, 1)])
    split = graph(9, petals + [(5, 8), (8, 1)])
    assert positive_diameter(unit) == 5
    assert positive_diameter(split) == 7


def fan(m, t):
    edges = [(1, 0)]
    for v in range(2, m):
        edges.extend([(0, v), (v, 1 if v < t + 2 else 0)])
    return graph(m, edges)


def triangle(a, b, c, d):
    edges = [(0, 1), (1, 2), (0, 2)]
    i = 3
    for source, target, number in ((1, 0, a), (2, 0, b), (2, 1, c), (1, 1, d)):
        for _ in range(number):
            edges.extend([(source, i), (i, target)])
            i += 1
    return graph(i, edges)


def extremizers(m):
    """The order m extremizers at positive diameter three, allowing repetitions."""
    for t in range(1, m - 1):
        rows = fan(m, t)
        yield rows
        yield graph(m, ((j, i) for i, row in enumerate(rows) for j in row))
    for a, b, c in product(range(1, m - 2), repeat=3):
        d = m - 3 - a - b - c
        if d >= 0:
            yield triangle(a, b, c, d)


def signature(rows):
    k, links = compress(rows)
    return k, canonical(k, links)


def all_rows(m, p):
    """All row sets with positive outdegrees in nondecreasing order."""
    options = {}
    for i, d in product(range(m), range(1, m)):
        options[i, d] = [sum(1 << v for v in subset)
                         for subset in combinations([v for v in range(m) if v != i], d)]
    for degrees in combinations_with_replacement(range(1, m), m):
        if sum(degrees) == p:
            yield from product(*(options[i, d] for i, d in enumerate(degrees)))


def bounded(rows, n):
    """Reachability in one through n steps by Boolean unions."""
    full = (1 << len(rows)) - 1
    for start, edges in enumerate(rows):
        seen = edges
        for _ in range(n - 1):
            new = seen
            while new:
                least = new & -new
                seen |= rows[least.bit_length() - 1]
                new -= least
            if seen == full:
                break
        if seen != full:
            return False
    return True


def exhaustive(m, n, p, exact=False):
    values = set()
    for rows in all_rows(m, p):
        if bounded(rows, n) and (not exact or not bounded(rows, n - 1)):
            adjacency = [{v for v in range(m) if mask & (1 << v)} for mask in rows]
            values.add(signature(adjacency))
    return values


def check_classes():
    for m, n, p in ((3, 3, 3), (4, 3, 5), (5, 5, 7), (6, 5, 8), (6, 4, 7)):
        for exact in (False, True):
            reps = [signature(g) for g in representatives(m, n, p, exact=exact)]
            assert len(reps) == len(set(reps))
            assert set(reps) == exhaustive(m, n, p, exact=exact)
    assert minimum(7, 4) == 9
    for m in range(3, 12):
        patterns = set()
        for rows in extremizers(m):
            assert sum(map(len, rows)) == 2 * m - 3
            assert positive_diameter(rows) == 3
            patterns.add(signature(rows))
        assert len(patterns) == (1 if m == 3 else 2 * m - 6 + comb(m - 3, 3))
        if m <= 6:
            assert exhaustive(m, 3, 2 * m - 3) == patterns
            for p in range(m, 2 * m - 3):
                assert not exhaustive(m, 3, p)
    for r, expected in ((1, [1, 2, 4, 6, 9, 12, 16]), (2, [1, 4, 19, 57, 150, 322])):
        for m, count in enumerate(expected, r + 2):
            reps = [signature(g) for g in representatives(m, m - r)]
            assert len(set(reps)) == len(reps) == count
            if m <= 6:
                assert set(reps) == exhaustive(m, m - r, m + r)


if __name__ == "__main__":
    check_sharpness()
    check_templates()
    check_classes()
    print("Expansion, truncation, sharp examples and isomorphism classes agree.")
