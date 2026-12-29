"""Direct checks for diameter-three savings. Requires only Python 3.10+."""

from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions.")


def adjacency(n, edges):
    graph = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        graph[u].add(v)
        graph[v].add(u)
    return graph


def reaches(graph, r):
    for x in range(len(graph)):
        seen = {x}
        for _ in range(r):
            seen |= set().union(*(graph[u] for u in seen))
        if len(seen) != len(graph):
            return False
    return True


def check(n, g, h):
    assert not (g & h)
    old = adjacency(n, g)
    added = adjacency(n, h)
    final = adjacency(n, g | h)
    d = max(map(len, old), default=0)
    cap = d + 1
    roots = set()
    for u, neighbors in enumerate(added):
        if not neighbors:
            roots.add(u)
        else:
            leaves = {v for v in neighbors if len(added[v]) == 1}
            if leaves:
                roots.add(min(leaves))
    t = len(roots)
    assert t + len(h) >= n
    c = [len(roots & a) for a in final]
    assert all(a <= cap for a in c)
    assert sum(c) <= cap*t
    traffic = 2*sum(c[u]*c[v] for u, v in h)
    assert traffic <= 2*cap*sum(c) + 2*cap**2*(len(h) + t - n)
    if reaches(final, 3):
        assert t**2 <= t + cap**3*t + traffic
        assert n - len(h) <= 1 + (d+3)*cap**2
        return True
    return False


def small():
    for n in range(6):
        pairs = list(combinations(range(n), 2))
        for tags in product(range(3), repeat=len(pairs)):
            g = {e for e, tag in zip(pairs, tags) if tag == 1}
            h = {e for e, tag in zip(pairs, tags) if tag == 2}
            check(n, g, h)
    assert not check(5, {(i, i+1) for i in range(4)}, set())


def examples():
    for q in range(1, 6):
        vertices = list(product(range(q), repeat=3))
        original = {(i, j) for i, j in combinations(range(q**3), 2)
                    if sum(a != b for a, b in zip(vertices[i], vertices[j])) == 1}
        if q >= 2:
            for k in (0, 1, 8):
                core = q**3
                n = core + k
                chain = [0, *range(core, n), 1]
                start = original.difference({(0, 1)})
                start.update(tuple(sorted(edge)) for edge in zip(chain, chain[1:]))
                star = {(0, i) for i in range(1, q**2)}
                star.update((0, i) for i in range(core, n))
                extra = star - start
                assert len(extra) == k + (q-1)**2
                graph = adjacency(n, start)
                assert max(map(len, graph)) == 3*(q-1)
                assert reaches(graph, n-1)
                assert check(n, start, extra)
        hub = q**3
        for k in [0, 1, 9]:
            n = hub + 1 + k
            added = {(i, hub) for i, x in enumerate(vertices) if x[0] == 0}
            added |= {(hub, i) for i in range(hub+1, n)}
            assert len(added) == q**2 + k
            assert n - len(added) == q**3 - q**2 + 1
            assert check(n, original, added)
            assert max(map(len, adjacency(n, original))) == 3*(q-1)
            # A path through the extra vertices gives a connected initial graph.
            connected = original | {(i, i+1) for i in range(hub-1, n-1)}
            assert max(map(len, adjacency(n, connected))) <= 3*q
            assert reaches(adjacency(n, connected), n-1)
            assert check(n, connected, added - connected)
    for C in range(31):
        for minimum in range(13):
            q = 9*C + minimum + 2
            assert 3*q >= minimum and q**3 - q**2 + 1 > C*(3*q)**2


small()
examples()
print("Diameter and charging inequalities passed.")
