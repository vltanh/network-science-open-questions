"""Reconstruct the graphs from their edges and compare shortest path lengths."""

from collections import deque
from functools import cache
from itertools import combinations, product


def distances(vertices, edges):
    adj = {v: set() for v in vertices}
    for u, v in edges:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
    result = {}
    for root in adj:
        row = {root: 0}
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in row:
                    row[v] = row[u] + 1
                    queue.append(v)
        if len(row) != len(adj):
            return None
        result[root] = row
    return result


def expand(names, sizes, edges):
    groups = {i: [i + str(j) for j in range(n)] for i, n in zip(names, sizes, strict=True)}
    vertices = [u for group in groups.values() for u in group]
    graph = [e for i, j in edges.split() for e in product(groups[i], groups[j])]
    return distances(vertices, graph)


def scores(d, names, expected):
    assert d is not None
    for i, value in zip(names, expected, strict=True):
        assert all(sum(row.values()) == value for v, row in d.items() if v[0] == i)


def cap(d, x, y, r):
    return sum(max(-r, min(r, d[y][v] - d[x][v])) for v in d)


def witnesses():
    for m in (0, 1, 2, 3, 8, 19):
        names = "xzwurPAB"
        sizes = [1, 1, 1, 1, 1, m+2, m+2, m+1]
        common = "xw xu xr xP zu zr zA zB wA uB"
        original = expand(names, sizes, common + " zw")
        assert len(original) == 3*m+10
        scores(original, names, [5*m+13, 5*m+14, 5*m+14, 5*m+15,
                                 6*m+16, 8*m+21, 7*m+18, 7*m+18])
        assert max(original["x0"].values()) == 2
        assert original["x0"]["w0"] == 1 and original["x0"]["z0"] == 2
        assert cap(original, "x0", "z0", 1) == -m-1
        for extra, offset in ((" zw xz", 11), (" xz", 12)):
            d = expand(names, sizes, common + extra)
            scores(d, "xz", [5*m+12, 4*m+offset])
            assert min(sum(row.values()) for row in d.values()) == 4*m+offset
    names = "xyzqABcDEP"
    sizes = [1, 1, 1, 1, 3, 3, 1, 2, 7, 3]
    edges = "xA Az zy xB Bq qy xc cD DE Ey xP"
    original = expand(names, sizes, edges)
    scores(original, names, [42, 43, 49, 49, 52, 52, 44, 47, 54, 63])
    assert max(original["x0"].values()) == original["x0"]["y0"] == 3
    for i, score in zip(names, [0, 1, 1, 1, 10, 10, 2, 3, 1, 21], strict=True):
        assert all(cap(original, "x0", v, 1) == score for v in original if v[0] == i)
    assert [cap(original, "x0", "y0", r) for r in (1, 2, 3)] == [1, -2, 1]
    scores(expand(names, sizes, edges + " xz"), names, [40, 39, 41, 49, 52, 51, 43, 47, 54, 61])


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def exhaustive(n):
    vertices = range(n)
    pairs = tuple(combinations(vertices, 2))

    @cache
    def table(edges):
        return distances(vertices, edges)

    def safe(d, x):
        return min(sum(row.values()) for row in d.values()) == sum(d[x].values())

    for edges in subsets(pairs):
        d = table(edges)
        if d is None:
            continue
        for x in vertices:
            def check(h):
                assert h and all(h[x][v] <= d[x][v] for v in vertices)
                for y in vertices:
                    assert sum(h[y].values()) - sum(h[x].values()) >= cap(d, x, y, h[x][y])
                return safe(h, x)

            if max(d[x].values()) <= 2 and all(sum(d[x].values()) < sum(d[y].values())
                                              for y in vertices if y != x):
                assert all(7 <= n + 3*cap(d, x, y, 1) for y in vertices if d[x][y] == 2)
            new = [e for e in pairs if x in e and e not in edges]
            singles = {e: table(edges | {e}) for e in new}
            one_safe = all([safe(d, x)] + [safe(h, x) for h in singles.values()])
            switches_safe = True
            for e, h in singles.items():
                z = sum(e) - x
                assert sum(h[z].values()) - sum(h[x].values()) == cap(d, x, z, 1)
                for f in edges:
                    if z in f and d[x][sum(f)-z] <= d[x][z]:
                        switches_safe &= check(table((edges - {f}) | {e}))
            for batch in subsets(new):
                h = table(edges | batch)
                assert check(h) or not one_safe
                for y in vertices:
                    assert any(all(g[y][v] - g[x][v] <= h[y][v] - h[x][v] for v in vertices)
                               for g in [d] + [singles[e] for e in batch])
            if max(d[x].values()) <= 2:
                assert all(cap(d, x, y, 1) <= sum(d[y].values()) - sum(d[x].values())
                           for y in vertices)
                unbeaten = all(cap(d, x, y, 1) >= 0 for y in vertices)
                assert unbeaten == one_safe == (one_safe and switches_safe)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so Python checks assertions.")
    witnesses()
    for order in range(1, 6):
        exhaustive(order)
    print("Distance checks passed.")
