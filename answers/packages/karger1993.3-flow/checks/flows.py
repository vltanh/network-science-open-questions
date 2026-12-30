"""Exact finite tests of parallel flow repair, with sequential reference primitives."""
from collections import Counter, deque
from itertools import combinations, product
from random import Random


def path(graph, a, b, threshold):
    pred = {a: None}
    todo = deque([a])
    while todo:
        x = todo.popleft()
        if x == b:
            out = []
            while x != a:
                out.append((pred[x], x))
                x = pred[x]
            return out[::-1]
        for y, cap in enumerate(graph[x]):
            if cap >= threshold and y not in pred:
                pred[y] = x
                todo.append(y)
    return None


def rounded(w, q, s, t):
    n = len(w)
    a = [[v // q for v in row] for row in w]
    while p := path(a, s, t, 1):
        delta = min(a[x][y] for x, y in p)
        for x, y in p:
            a[x][y] -= delta
            a[y][x] += delta
    return [[w[i][j] // q * q - a[i][j] * q for j in range(n)] for i in range(n)]


def partitions(R):
    colors = {}
    for x in range(len(R)):
        if x not in colors:
            colors[x] = 0
            todo = [x]
            while todo:
                y = todo.pop()
                for z in range(len(R)):
                    if not (R[y][z] or R[z][y]):
                        if z not in colors:
                            colors[z] = 1 - colors[y]
                            todo.append(z)
                        assert colors[z] != colors[y]
    return [sorted((i for i in colors if colors[i] == k), key=lambda i: sum(R[i]))
            for k in (0, 1)]


def route(R, c, M, b, chains, seen):
    a, z = sorted(chains, key=len, reverse=True)
    U = set(a + z)
    assert U and sum(b.values()) == 0
    assert set(b) == U

    def closed(A):
        return all(not R[i][j] for i in A for j in U - A)

    def slack(A):
        return sum(c[i][j] for i in A for j in U - A) - sum(b[i] for i in A)

    candidates = [set(a[:i] + z[:j]) for i in range(len(a) + 1)
                  for j in range(len(z) + 1)]
    assert all(0 <= slack(A) <= M for A in candidates if closed(A))
    if len(a) == 1:
        return {(i, j): max(0, b[i]) for i in U for j in U if i != j}
    mid = len(a) // 2
    u, v = a[mid - 1:mid + 1]
    assert R[v][u]
    A = min((X for X in candidates if u in X and v not in X and closed(X)), key=slack)
    B = U - A
    r = slack(A)
    if r:
        seen['positive return'] += 1
    out = {(i, j): c[i][j] for i in A for j in B}
    out[v, u] = r
    left = {i: b[i] - sum(c[i][j] for j in B) + r * (i == u) for i in A}
    right = {j: b[j] + sum(c[i][j] for i in A) - r * (j == v) for j in B}
    for child in (left, right):
        groups = [[i for i in chain if i in child] for chain in chains]
        out.update(route(R, c, M, child, groups, seen))
    return out


def witness(w, m, lam, s, t, seen):
    n = len(w)
    V = range(n)
    if lam == 0:
        seen["zero"] += 1
        return [[0] * n for _ in V]
    L = 16 * m * m * (n + 4) * (2 * m + 1)
    q = max(1, lam // L)
    f = rounded(w, q, s, t)
    D = lam - sum(f[s])
    assert 0 <= D <= m * q
    if not D:
        seen['no correction'] += 1
        return f
    M = (2 * m + 1) * D
    H = (n + 4) * M
    assert 16 * m * H <= lam
    res = [[w[i][j] - f[i][j] for j in V] for i in V]
    paths = {(i, j): path(res, i, j, H) for i in V for j in V}
    reach = {(i, j) for (i, j), p in paths.items() if p is not None}
    rep = [min(j for j in V if (i, j) in reach and (j, i) in reach) for i in V]
    roots = sorted(set(rep))
    ix = [roots.index(x) for x in rep]
    U = range(len(roots))
    R = [[(i, j) in reach for j in roots] for i in roots]
    d = [[0 for _ in U] for _ in U]
    for i in V:
        for j in V:
            if ix[i] != ix[j]:
                d[ix[i]][ix[j]] += res[i][j]
    assert sum(d[i][j] for i in U for j in U if not R[i][j]) * 8 <= lam
    assert len(roots) == 1 or all(sum(d[i][j] + d[j][i] for j in U) >= 2 * lam for i in U)
    b = {i: D * ((i == ix[s]) - (i == ix[t])) for i in U}
    chains = partitions(R)
    seen['width two' if chains[1] else 'chain'] += 1
    c = [[min(D, value) for value in row] for row in d]
    g = route(R, c, M, b, chains, seen)
    assert all(sum(g.get((i, j), 0) - g.get((j, i), 0) for j in U) == b[i] for i in U)
    flow = Counter()

    def lift(i, j, units):
        for e in paths[i, j]:
            flow[e] += units

    for (x, y), amount in g.items():
        assert 0 <= amount <= (M if R[x][y] else c[x][y])
        if R[x][y]:
            lift(roots[x], roots[y], amount)
            continue
        for i in V:
            for j in V:
                if ix[i] == x and ix[j] == y:
                    part = min(amount, res[i][j])
                    lift(roots[x], i, part)
                    flow[i, j] += part
                    lift(j, roots[y], part)
                    amount -= part
        assert amount == 0
    lift(s, rep[s], D)
    lift(rep[t], t, D)
    assert all(0 <= flow[i, j] <= res[i][j] for i in V for j in V)
    return [[f[i][j] + flow[i, j] - flow[j, i] for j in V] for i in V]


def check(n, edges, seen):
    V = range(n)
    a = [[0 for _ in V] for _ in V]
    for i, j, w in edges:
        a[i][j] += w
        a[j][i] += w
    cuts = {}
    for x in product(range(2), repeat=n-1):
        if any(x):
            X = (0,) + x
            cuts[X] = sum(w for i, j, w in edges if X[i] != X[j])
    val = min(cuts.values())
    w = [[min(v, val) for v in row] for row in a]
    seen['instances'] += 1
    for i, j in combinations(V, 2):
        if any(X[i] != X[j] and c == val for X, c in cuts.items()):
            for s, t in ((i, j), (j, i)):
                f = witness(w, len(edges), val, s, t, seen)
                for u in V:
                    assert sum(f[u]) == val * ((u == s) - (u == t))
                    assert all(f[u][v] == -f[v][u] and abs(f[u][v]) <= a[u][v] for v in V)


def main():
    seen = Counter()
    B = 10**45 + 12347
    check(2, [(0, 1, 5)], seen)
    for n in range(2, 5):
        pairs = list(combinations(range(n), 2))
        for a in product((0, B, 2 * B + 1), repeat=len(pairs)):
            check(n, [(i, j, w) for (i, j), w in zip(pairs, a) if w], seen)
    rng = Random(1977)
    for n in range(4, 11):
        ring = [(i, (i+1) % n, B) for i in range(n)]
        check(n, ring, seen)
        check(n, ring[:-1], seen)
        for _ in range(5):
            check(n, ring + [(i, j, rng.randrange(1, 13))
                              for i, j in combinations(range(n), 2) if rng.random() < .3], seen)
    assert all(seen[x] for x in ('chain', 'width two', 'no correction', 'positive return'))
    print(dict(seen))


if __name__ == '__main__':
    main()
