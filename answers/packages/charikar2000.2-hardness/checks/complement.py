"""Exact tests on missing paths and cycles, and on bipartite regular deletions."""

from itertools import combinations, product


def order_components(adj):
    """Return a traversal of each component and whether its last edge closes a cycle."""
    visited = set()
    for start in sorted(range(len(adj)), key=lambda v: len(adj[v])):
        if start in visited:
            continue
        cycle = len(adj[start]) == 2
        v = start
        component = []
        while True:
            visited.add(v)
            component.append(v)
            following = adj[v] - visited
            if not following:
                break
            v = min(following)
        yield component, cycle


def relax(table, key, q):
    if key not in table or table[key] > q:
        table[key] = q


def losses(adj):
    """Minimum missing edge count at every pair of side sizes."""
    if any(len(row) > 2 for row in adj):
        raise ValueError("The missing graph must have maximum degree at most two.")
    table = {(0, 0): 0}
    for component, cycle in order_components(adj):
        states = {(s, t, None, None): q for (s, t), q in table.items()}
        for _ in component:
            next_states = {}
            for (s, t, first, last), q in states.items():
                for label in [0, 1, 2]:
                    key = (s + (label == 1), t + (label == 2),
                           label if first is None else first, label)
                    relax(next_states, key, q + ({last, label} == {1, 2}))
            states = next_states
        table = {}
        for (s, t, first, last), q in states.items():
            relax(table, (s, t), q + (cycle and {first, last} == {1, 2}))
    return table


def profiles(n, least=(1, False)):
    if not n:
        yield ()
    for size in range(least[0], n + 1):
        for cycle in [False, True]:
            if (cycle and size < 3) or (size, cycle) < least:
                continue
            for tail in profiles(n - size, (size, cycle)):
                yield ((size, cycle),) + tail


def test_tables(n):
    for spec in profiles(n):
        adj = [set() for _ in range(n)]
        edges = []
        base = 0
        for size, cycle in spec:
            edges.extend((i, i + 1) for i in range(base, base + size - 1))
            if cycle:
                edges.append((base, base + size - 1))
            base += size
        for i, j in edges:
            adj[i].add(j)
            adj[j].add(i)
        expected = {}
        for labels in product(range(3), repeat=n):
            s, t = labels.count(1), labels.count(2)
            q = sum(labels[i] * labels[j] == 2 for i, j in edges)
            relax(expected, (s, t), q)
        assert expected == losses(adj), spec


def build(n, h, k, w):
    """Return the missing graph on the row construction."""
    assert w >= max(n, k) and k >= 3
    rows = tuple(product(range(w), range(2)))
    vertices = tuple(product(range(n), rows, rows))
    adj = {v: set() for v in vertices}

    def link(x, y):
        assert y not in adj[x] and x[2][1] != y[2][1]
        adj[x].add(y)
        adj[y].add(x)

    def socket(r, s):
        i, b = r
        j, c = s
        return j, c if i == j else b ^ c ^ (i < j)

    for v in range(n):
        for r in rows:
            for i, shift in product(range(w), range(k - 1)):
                link((v, r, (i, 1)), (v, r, ((i + shift) % w, 0)))
        for r, s in combinations(rows, 2):
            link((v, r, socket(r, s)), (v, s, socket(s, r)))
        for j in range(w):
            if tuple(sorted((v, j))) not in h:
                link((v, (j, 0), (j, 0)), (v, (j, 1), (j, 1)))
    for u, v in h:
        for c in range(2):
            link((u, (v, c), (v, c)), (v, (u, 1-c), (u, 1-c)))
    assert all(len(row) == k for row in adj.values())
    return adj


def test_regular(a, k):
    n = 2 * a
    w = 3 * a**2 + k
    m = 2 * w
    original = tuple(combinations(range(a), 2))
    for mask in product(range(2), repeat=len(original)):
        f = {edge for edge, active in zip(original, mask) if active}
        h = set(combinations(range(n), 2)) - f
        adj = build(n, h, k, w)
        seed = next(iter(adj))
        stack = [seed]
        visited = {seed}
        while stack:
            for y in adj[stack.pop()] - visited:
                visited.add(y)
                stack.append(y)
        assert len(visited) == n * m**2
        between = [(x[0], y[0]) for x, nbr in adj.items() for y in nbr if x[0] < y[0]]
        assert sorted(between) == sorted((*h, *h))
        for side in combinations(range(n), a):
            q = sum((u in side) != (v in side) for u, v in between)
            cut = sum((u in side) != (v in side) for u, v in f)
            assert q == 2 * (a*a - cut)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for size in range(9):
        test_tables(size)
    for size, degree in product(range(1, 4), (3, 4, 7)):
        test_regular(size, degree)
    print("Path and cycle tables, bipartition, regularity, connectivity and cut costs passed.")
