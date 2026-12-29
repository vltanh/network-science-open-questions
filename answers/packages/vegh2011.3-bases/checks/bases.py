"""Exact vertex deletion, lexicographic cost and base inequalities. Run with assertions enabled."""

from functools import cache
from itertools import combinations, product


def components(vertices, edges):
    parts = [{v} for v in vertices]
    for x, y in edges:
        if x in vertices and y in vertices:
            a = next(p for p in parts if x in p)
            b = next(p for p in parts if y in p)
            if a != b:
                a.update(b)
                parts.remove(b)
    return tuple(map(frozenset, parts))


def separators(n, edges):
    for k in range(n - 1):
        parts = (components(set(range(n)).difference(cut), edges)
                 for cut in combinations(range(n), k))
        clumps = [p for p in parts if len(p) > 1]
        if clumps:
            return k, clumps
    return n - 1, []


def compatible(x, y):
    if any(all(t <= a for t in y if t != b) and all(t <= b for t in x if t != a)
           for a in x for b in y):
        return True
    return not any(a & b and c & d and a != c and b != d
                   for a in x for c in x for b in y for d in y)


def skeleton(clumps):
    chosen = []
    for x in clumps:
        if all(compatible(x, y) for y in chosen):
            chosen.append(x)
    return chosen


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def vectors(n, family):
    """Compute achievable covered copy counts by enumerating labelled matchings."""
    shores, piece = [], []
    for c, parts in enumerate(family):
        union = frozenset().union(*parts)
        for i, p in enumerate(parts):
            shores.extend([union - p, p])
            piece.extend([(c, i)] * 2)

    def before(s, t):
        c, i = piece[s]
        d, j = piece[t]
        if c == d:
            return s % 2 == 0 and t % 2 == 1 and i != j and min(i, j) == 0
        return shores[s ^ 1] <= shores[t ^ 1] and shores[t] <= shores[s]

    slots = range(len(shores))
    neighbors = [sum(1 << (t ^ 1) for t in slots if before(s, t)) for s in slots]

    @cache
    def labels(mask):
        if not mask:
            return {(0,) * n}
        s = next(positions(mask))
        rest = mask ^ (1 << s)
        result = set()
        for d in labels(rest):
            for v in shores[s]:
                if d[v] < n:
                    result.add(d[:v] + (d[v] + 1,) + d[v + 1:])
        for t in positions(rest & neighbors[s]):
            result.update(labels(rest ^ (1 << t)))
        return result

    return labels((1 << len(shores)) - 1)


def certify(family):
    n = len(next(iter(family)))
    sets = [tuple(positions(i)) for i in range(1 << n)]

    def subtotal(x, s):
        return sum(x[j] for j in s)

    r = [max(subtotal(x, s) for x in family) for s in sets]
    for a in range(1 << n):
        for b in range(a):
            assert r[a] + r[b] >= r[a | b] + r[a & b]
    bounds = [range(r[1 << i] + 1) for i in range(n)]
    points = {x for x in product(*bounds) if sum(x) == r[-1] and
              all(subtotal(x, s) <= r[m] for m, s in enumerate(sets))}
    assert points == family


def degrees(n, edges):
    return tuple(sum(v in e for e in edges) for v in range(n))


def winners(family, cost):
    def value(d):
        return sum(x * y for x, y in zip(d, cost)), sum(d)
    best = min(map(value, family))
    return frozenset(d for d in family if value(d) == best)


def check(n):
    pairs = list(combinations(range(n), 2))
    full = (1 << len(pairs)) - 1
    edges = [[pairs[i] for i in positions(m)] for m in range(full + 1)]
    table = [separators(n, es) for es in edges]
    degree = [degrees(n, es) for es in edges]

    @cache
    def offers(g):
        return vectors(n, skeleton(table[g][1]))

    @cache
    def projected(g, k, forced):
        d = degree[forced]
        if table[g | forced][0] >= k:
            return {d}
        return {tuple(a + b for a, b in zip(d, e)) for e in offers(g | forced)}

    checked = set()
    for g, (kap, _) in enumerate(table):
        if n == 5 and tuple(sorted(degree[g])) != degree[g]:
            continue
        for k in range(1, n):
            if kap + 1 < k and k < n - 3:
                continue
            f = full ^ g
            feasible = set()
            while True:
                if table[g | f][0] >= k:
                    feasible.add(degree[f])
                if not f:
                    break
                f = (f - 1) & (full ^ g)
            for cost in product((-1, 0, 1), repeat=n):
                optimal = winners(feasible, cost)
                if kap + 1 >= k:
                    forced = sum(1 << i for i in positions(full ^ g)
                                 if sum(cost[v] for v in pairs[i]) < 0)
                    assert optimal == winners(projected(g, k, forced), cost)
                if optimal not in checked:
                    certify(optimal)
                    checked.add(optimal)


def witnesses():
    g = [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4)]
    f, h = [(0, 4)], [(0, 3), (3, 4)]
    copy = g + [(i + 5, j + 5) for i, j in g]
    a, b = [(0, 5), (4, 9)], [(0, 3), (3, 5), (4, 9)]
    for n, graph, short, long, leaves in (
        (5, g, f, h, [0, 4]), (10, copy, a, b, [0, 4, 5, 9])
    ):
        c = [int(i != 3) for i in range(n)]
        assert all(c[i] + c[j] > 0 for i, j in combinations(range(n), 2))
        assert all(degrees(n, graph)[v] == 1 and c[v] == 1 for v in leaves)
        assert len(short) < len(long)
        for aug in (short, long):
            assert set(graph).isdisjoint(aug)
            assert separators(n, graph + aug)[0] >= 2
            assert sum(c[i] + c[j] for i, j in aug) == len(leaves)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    witnesses()
    for order in range(2, 6):
        check(order)
    print("Cost witnesses, optimal copy counts and integer base points agree.")
