"""Check frontier bounds by direct deletion and exhaustive subset tests."""
from itertools import combinations, product


def subsets(items):
    items = tuple(items)
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def graphs(n):
    for edges in subsets(combinations(range(n), 2)):
        yield graph(n, edges)


def union_core(h, s, k):
    result = set()
    for part in subsets(range(len(h))):
        if all(s[x] + sum(y in h[x] for y in part) >= k for x in part):
            result.update(part)
    return result


def trace(h, s, k, start):
    states = [set(start)]
    while True:
        live = states[-1]
        removed = {x for x in live if len(h[x] & live) + s[x] < k}
        if not removed:
            return states
        states.append(live - removed)


def transition(g, k):
    zero = [0] * len(g)
    start = trace(g, zero, k - 1, range(len(g)))[-1]
    return trace(g, zero, k, start)


def witness(h, s, k, inside):
    n = len(h)
    clique = set(range(n, n + k + 1))
    g = [a.copy() for a in h] + [clique - {x} for x in sorted(clique)]
    for x in range(n):
        quota = max(s[x], k - 1 - len(h[x])) if inside else s[x]
        for y in range(n, n + quota):
            g[y].add(x)
            g[x].add(y)
    states = transition(g, k)
    assert states[-1] == clique
    assert all(len(g[x] & clique) >= s[x] for x in range(n))
    return [a - clique for a in states]


def patterns():
    for n in range(5):
        for h in graphs(n):
            for k in range(2, 6):
                for s in product(range(1, k), repeat=n):
                    target = union_core(h, s, k)
                    assert trace(h, s, k, range(n))[-1] == target
                    if target:
                        continue
                    for inside in (False, True):
                        start = range(n) if inside else union_core(h, s, k - 1)
                        assert witness(h, s, k, inside) == trace(h, s, k, start)


def hosts():
    for g in graphs(6):
        for k in (2, 3, 4):
            states = transition(g, k)
            core = states[-1]
            front = {x for x in range(6) if x not in core and g[x] & core}
            for f in subsets(front):
                if not f:
                    continue
                # Any omitted edge is an extra edge of the host.
                pairs = combinations(range(len(f)), 2)
                available = [(i, j) for i, j in pairs if f[j] in g[f[i]]]
                for edges in subsets(available):
                    h = graph(len(f), edges)
                    for s in product(*(range(1, len(g[x] & core) + 1) for x in f)):
                        starts = [union_core(h, s, k - 1)]
                        if states[0].issuperset(f):
                            starts.append(range(len(f)))
                        for start in starts:
                            live = trace(h, s, k, start)
                            assert not live[-1] and len(live) <= len(states)
                            for a, b in zip(live, states):
                                assert {f[i] for i in a} <= b


def paths():
    for t in (0, 1, 2, 3, 4, 19, 100):
        h = graph(t + 1, ((i, i + 1) for i in range(t)))
        for k in range(1, 7):
            for q in range(1, k + 2):
                s = [q] * len(h)
                stable = trace(h, s, k, range(t + 1))[-1]
                if q + int(t > 0) >= k:
                    assert stable == set(range(t + 1))
                    continue
                assert not stable
                for inside in (False, True):
                    states = witness(h, s, k, inside)
                    if q == k - 2 and t:
                        assert len(states) - 1 == t // 2 + 1
                        for r, live in enumerate(states):
                            assert live == set(range(r, t + 1 - r))
                    else:
                        assert len(states) - 1 == int(inside or q == k - 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    patterns()
    hosts()
    paths()
    print("Subset, witness, host and path checks passed.")
