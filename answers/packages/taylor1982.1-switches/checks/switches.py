"""Finite checks of transfer, prescribed neighbourhoods and hub deletion."""

from collections import defaultdict
from functools import cache
from itertools import combinations


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    g = [0] * n
    for a, b in edges:
        assert a != b and not (g[a] >> b) & 1
        g[a] |= 1 << b
        g[b] |= 1 << a
    return tuple(g)


def connected(g, keep):
    todo = keep & -keep
    seen = todo
    while todo:
        a = todo & -todo
        todo ^= a
        fresh = keep & g[a.bit_length() - 1] & ~seen
        seen |= fresh
        todo |= fresh
    return seen == keep


@cache
def kappa(g, active):
    vertices = tuple(members(active))
    for k in range(len(vertices) - 1):
        for deleted in combinations(vertices, k):
            if not connected(g, active ^ sum(1 << v for v in deleted)):
                return k
    return len(vertices) - 1


def switch(g, u, v, x, y):
    assert len({u, v, x, y}) == 4
    h = list(g)
    for a, b in ((u, x), (v, y)):
        assert (g[a] >> b) & 1
        h[a] ^= 1 << b
        h[b] ^= 1 << a
    for a, b in ((v, x), (u, y)):
        assert not (g[a] >> b) & 1
        h[a] |= 1 << b
        h[b] |= 1 << a
    return tuple(h)


def only(g, u, v):
    return g[u] & ~g[v] & ~(1 << v)


def choices(g, u, v, x, k):
    active = (1 << len(g)) - 1
    for y in members(only(g, v, u)):
        h = switch(g, u, v, x, y)
        if kappa(h, active) >= k:
            yield y, h


def directed(g, d, k):
    for u in range(len(g)):
        for v in range(len(g)):
            if d[u] <= d[v]:
                for x in members(only(g, u, v)):
                    assert next(choices(g, u, v, x, k), None)


def normalize(g, d, k):
    for x in range(len(g)):
        order = sorted((i for i in range(len(g)) if i != x), key=lambda i: (-d[i], i))
        star = sum(1 << i for i in order[:d[x]])
        h = g
        for _ in range((star & ~g[x]).bit_count()):
            u = next(members(h[x] & ~star))
            v = next(members(star & ~h[x]))
            assert d[u] <= d[v]
            _, h = next(choices(h, u, v, x, k))
        assert h[x] == star and tuple(map(int.bit_count, h)) == d


def deletion(g, d, k, full):
    active = (1 << len(g)) - 1
    ordered = sorted(d)
    hubs = 0
    for v, dv in enumerate(d):
        s = len(g) - dv - 1
        if all(a >= k + i for i, a in enumerate(ordered[:s])):
            hubs += 1
            residual = active ^ (1 << v)
            assert (full >= k) == (kappa(g, residual) >= k - 1)
    return hubs >= k - 2


def family_walk(family):
    unseen = set(family)
    todo = [unseen.pop()]
    while todo:
        g = todo.pop()
        for u, v in combinations(range(len(g)), 2):
            for x in members(only(g, u, v)):
                for y in members(only(g, v, u)):
                    h = switch(g, u, v, x, y)
                    if h in unseen:
                        unseen.remove(h)
                        todo.append(h)
    assert not unseen


def enumerate_graphs(n):
    edges = tuple(combinations(range(n), 2))
    active = (1 << n) - 1
    families = defaultdict(list)
    for bits in range(1 << len(edges)):
        g = graph(n, (edges[i] for i in members(bits)))
        d = tuple(map(int.bit_count, g))
        full = kappa(g, active)
        if full:
            directed(g, d, full)
            normalize(g, d, full)
        for k in range(1, n):
            covered = deletion(g, d, k, full)
            if covered and 2 <= k <= full:
                families[k, d].append(g)
    for family in families.values():
        family_walk(family)
    kappa.cache_clear()
    print(f"order {n} passed", flush=True)


def obstruction():
    base = [(0, 5), (0, 3), (3, 1), (1, 5), (0, 4), (4, 2), (2, 5)]
    g = graph(7, base + [(6, i) for i in range(5)])
    assert kappa(g, 127) == 3
    assert not list(choices(g, 0, 5, 6, 3))
    assert [y for y, _ in choices(g, 5, 0, 1, 3)] == [3]
    assert set(members(g[3])) == {0, 1, 6}
    assert set(members(only(g, 0, 5))) == {3, 4, 6}
    for u, v, x, y in ((0, 5, 6, 1), (0, 5, 6, 2), (5, 0, 1, 4), (5, 0, 1, 6)):
        assert not connected(switch(g, u, v, x, y), 127 ^ 1 ^ 64)
    print("degree order and fixed neighbourhood obstructions passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O so that assertions are enabled")
    obstruction()
    for order in range(2, 7):
        enumerate_graphs(order)
