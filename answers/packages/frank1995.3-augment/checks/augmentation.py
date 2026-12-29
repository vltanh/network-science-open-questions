"""Exact vertex deletion and matching tests. Run with assertions enabled."""

from functools import cache
from itertools import combinations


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


def matching_loads(n, family):
    """All degree vectors from maximum auxiliary matchings and legal labels."""
    shores, piece = [], []
    for clump_id, parts in enumerate(family):
        union = frozenset().union(*parts)
        for i, p in enumerate(parts):
            shores.extend([union - p, p])
            piece.extend([(clump_id, i)] * 2)

    def blocked(s, t):
        c, i = piece[s]
        d, j = piece[t]
        return c == d and i != j and min(i, j) > 0

    def before(s, t):
        c, i = piece[s]
        d, j = piece[t]
        if c == d:
            return s % 2 == 0 and t % 2 == 1 and i != j and not blocked(s, t)
        return shores[s ^ 1] <= shores[t ^ 1] and shores[t] <= shores[s]

    slots = range(len(shores))
    later = [sum(1 << t for t in slots if before(s, t)) for s in slots]
    for s in slots:
        assert not before(s, s) and not before(s, s ^ 1)
        for t in slots:
            if before(s, t):
                assert later[t] & ~later[s] == 0
                assert before(t ^ 1, s ^ 1) and not blocked(s, t)
                assert shores[t] <= shores[s]
            if s != t and not blocked(s, t) and shores[s] & shores[t]:
                if shores[s ^ 1] & shores[t ^ 1]:
                    assert before(s, t) or before(t, s)
    neighbors = [sum(1 << (t ^ 1) for t in positions(row)) for row in later]

    @cache
    def exposed(mask):
        if not mask:
            return 0
        s = next(positions(mask))
        rest = mask ^ (1 << s)
        return min([1 + exposed(rest)] + [exposed(rest ^ (1 << t))
                                          for t in positions(rest & neighbors[s])])

    @cache
    def labels(mask):
        if not mask:
            return {(0,) * n}
        s = next(positions(mask))
        rest = mask ^ (1 << s)
        result = set()
        if exposed(mask) == 1 + exposed(rest):
            for d in labels(rest):
                for v in shores[s]:
                    result.add(d[:v] + (d[v] + 1,) + d[v + 1:])
        for t in positions(rest & neighbors[s]):
            remainder = rest ^ (1 << t)
            if exposed(mask) == exposed(remainder):
                result.update(labels(remainder))
        return result

    return labels((1 << len(shores)) - 1)


def degrees(n, edges):
    return tuple(sum(v == x or v == y for x, y in edges) for v in range(n))


def check(n):
    pairs = list(combinations(range(n), 2))
    full = (1 << len(pairs)) - 1
    edge_lists = [[pairs[i] for i in positions(m)] for m in range(full + 1)]
    table = [separators(n, es) for es in edge_lists]
    loads = [degrees(n, es) for es in edge_lists]
    for g, (k, clumps) in enumerate(table):
        if not clumps:
            continue
        viable = []
        f = full ^ g
        while f:
            if table[g | f][0] > k:
                viable.append(f)
            f = (f - 1) & (full ^ g)
        best = min(map(int.bit_count, viable))
        optimal = [f for f in viable if f.bit_count() == best]
        target = {loads[f] for f in optimal}
        assert any(max(d) <= 2 for d in target)
        for f in optimal:
            assert len(components(set(range(n)), edge_lists[f])) == n - best
        for f in viable:
            assert any(all(d[v] <= loads[f][v] for v in range(n)) for d in target)
        for order in (clumps, reversed(clumps)):
            family = skeleton(order)
            for pieces in (family, [tuple(reversed(t)) for t in family]):
                assert matching_loads(n, pieces) == target


def boundary_examples():
    # Two parallel occurrences and a disjoint edge in a projected clump.
    x = [(0, 1), (2, 3), (2, 3)]
    y = [(0, 3), (2, 1), (2, 3)]
    assert degrees(4, x) == degrees(4, y)
    assert len(components(set(range(4)), x)) == 2
    assert len(components(set(range(4)), y)) == 1
    # No singleton augmentation contained in the diagonal pair is sufficient.
    path = [(0, 1), (1, 2), (2, 3)]
    assert separators(4, path + [(0, 2), (1, 3)])[0] == 2
    assert all(separators(4, path + [e])[0] == 1 for e in [(0, 2), (1, 3)])
    assert separators(4, path + [(0, 3)])[0] == 2
    # Complete graph less a matching, including maximal target order.
    for n in range(2, 11):
        forced = list(zip(range(0, n - 1, 2), range(1, n, 2)))
        g = [e for e in combinations(range(n), 2) if e not in forced]
        k, clumps = separators(n, g)
        assert k == n - 2
        assert matching_loads(n, skeleton(clumps)) == {degrees(n, forced)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for order in range(2, 7):
        check(order)
    boundary_examples()
    print("Vertex deletion, degree dominance, forests and matching loads agree.")
