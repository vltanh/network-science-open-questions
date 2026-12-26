"""Check the diameter formulas, the tree accounting and the exceptional family."""

from itertools import combinations, combinations_with_replacement, product

from extremal import minimum, optimizer, triangle


def masks(rows):
    return tuple(sum(1 << v for v in row) for row in rows)


def bits(row):
    while row:
        v = row & -row
        row -= v
        yield v.bit_length() - 1


def step(G, vertices):
    result = 0
    for i in bits(vertices):
        result |= G[i]
    return result


def diameters(G):
    """Boolean powers with an initially empty diagonal for positive returns."""
    all_vertices = (1 << len(G)) - 1
    ordinary = positive = 0
    for i, out in enumerate(G):
        seen = 0
        front = out
        d = 0
        while front:
            d += 1
            seen |= front
            if (seen | (1 << i)) != all_vertices:
                ordinary = max(ordinary, d + 1)
            if seen == all_vertices:
                break
            front = step(G, front) & ~seen
        if seen != all_vertices:
            return None
        positive = max(positive, d)
    return max(ordinary, 1), positive


def run(G, x):
    seen = set()
    while G[x].bit_count() == 1:
        if x in seen:
            return None
        seen.add(x)
        x = G[x].bit_length() - 1
    return len(seen), x


def tree_check(G, diameter):
    """Evaluate the subtree identities without the assumption of a violation."""
    m = len(G)
    n = diameter if diameter % 2 else diameter + 1
    k = n // 2
    if not 5 <= n < m - 1:
        return
    degree = [row.bit_count() for row in G]
    nu = sum(degree) - m + 1
    runs = [run(G, x) for x in range(m)]
    if None in runs:
        return
    s = max(length for length, _ in runs)
    if not 1 <= s <= k:
        return
    t = n - 2*s
    for x, (length, b) in enumerate(runs):
        if length != s:
            continue
        queue = [x]
        depth = {x: 0}
        children = [[] for _ in G]
        for u in queue:
            for v in bits(G[u]):
                if v not in depth:
                    children[u].append(v)
                    queue.append(v)
                    depth[v] = depth[u] + 1
        unused = [d - len(row) for d, row in zip(degree, children)]
        assert len(queue) == m and sum(unused) == nu
        size, exits, descendant = {}, {}, {}
        for u in reversed(queue):
            size[u] = 1 + sum(size[v] for v in children[u])
            exits[u] = unused[u] + sum(exits[v] for v in children[u])
            descendant[u] = {u}.union(*(descendant[v] for v in children[u]))
            assert exits[u] == 1 + sum(degree[v] - 1 for v in descendant[u])
        total = (k+1) * unused[b]
        for y in children[b]:
            cost = 1 + k*exits[y] - size[y]
            total += cost
            charges = {y: 2*k*unused[y]}
            omitted = set()
            for u in queue:
                if u == y or u not in descendant[y] or u in omitted:
                    continue
                h = depth[u] - s
                if h > t:
                    value = 2*(h-t)*(degree[u]-1) + 2*(s+t-h)*unused[u]
                elif exits[u] >= 2:
                    value = exits[u] - 2 + (2*s+t-h)*unused[u]
                else:
                    value = 2*s + t-h+1 - 2*size[u]
                    omitted.update(descendant[u] - {u})
                charges[u] = value
            assert min(charges.values()) >= 0 and sum(charges.values()) == 2*cost
            assert all(charges[u] >= 2*s for u in descendant[y] if G[u] >> x & 1)
            if not cost:
                for u in descendant[y]:
                    if depth[u] == s+t:
                        assert degree[u] >= 2
                        assert all(runs[v][0] == s for v in bits(G[u]))
        assert total == s + 1 + degree[b] + k*nu - m


def sorted_graphs(m, r):
    """Vertex relabeling permits a nonincreasing order of outdegrees."""
    rows = {(i, d): tuple(sum(1 << v for v in row) for row in
                         combinations([v for v in range(m) if v != i], d))
            for i in range(m) for d in range(1, min(r + 2, m))}
    full = (1 << m) - 1
    for deg in combinations_with_replacement(range(1, min(r + 2, m)), m):
        if sum(deg) != m + r:
            continue
        factors = [rows[i, d] for i, d in enumerate(reversed(deg))]
        for G in product(*factors):
            targets = 0
            for row in G:
                targets |= row
            if targets == full:
                yield G


def exhaustive():
    for m in range(3, 8):
        for r in range(4):
            for G in sorted_graphs(m, r):
                d = diameters(G)
                if d is None:
                    continue
                D, P = d
                assert m + r >= minimum(m, max(2, D), ordinary=True)
                assert m + r >= minimum(m, P)
                assert D <= P <= D+1
                if D <= 5 and m > 6:
                    reverse = tuple(sum(1 << i for i, row in enumerate(G) if row >> j & 1)
                                    for j in range(m))
                    if all(run(H, x)[0] < 2 for H in (G, reverse) for x in range(m)):
                        a, b = (sum(row.bit_count() > 1 for row in H) for H in (G, reverse))
                        assert m + abs(a-b) <= 2*r+4
                tree_check(G, D)


def triangles():
    for k in range(2, 10):
        n = 2*k+1
        for private in product(range(k+1), repeat=6):
            if sum(private) != 4*k:
                continue
            G = masks(triangle(private))
            D, P = diameters(G)
            assert (D <= n) == (P <= n) == (len(set(private)) == 1)
            if D == n:
                tree_check(G, D)


def examples():
    for n in range(2, 21):
        for m in range(n, 4*n+1):
            for ordinary in [False, True]:
                rows = optimizer(m, n, ordinary=ordinary)
                assert len(rows) == m
                assert all(i not in row and len(set(row)) == len(row)
                           and all(0 <= j < m for j in row) for i, row in enumerate(rows))
                assert sum(map(len, rows)) == minimum(m, n, ordinary=ordinary)
                G = masks(rows)
                D, P = diameters(G)
                assert (D == min(m-1, n)) if ordinary else (P == n)
                tree_check(G, D)
    m, n = 11, 5
    assert minimum(m, n) == 15 and m + 2*(m-2)//n == 14
    assert minimum(15, 7) == 18


if __name__ == "__main__":
    examples()
    triangles()
    exhaustive()
    print("Diameter, construction, tree and enumeration checks passed.")
