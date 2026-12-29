"""Integer checks for the profile recursion and multipartite embedding."""
from collections import defaultdict
from itertools import combinations
from random import Random


def verify(d, rows):
    for x, y in combinations(range(len(d)), 2):
        assert max(abs(f[x]-f[y]) for f in rows) == d[x][y]


def threshold(m, k):
    n = 1
    for _ in range(k):
        n = 3 + 3*m*n
    return n


def embed(d, subset):
    if len(subset) <= 3:
        return [d[x] for x in subset[1:]]
    a, b, c, *rest = subset
    groups = defaultdict(list)
    for z in rest:
        cyclic = [(a,b,c), (b,c,a), (c,a,b)]
        u, v, w = max(cyclic, key=lambda t: d[t[2]][z] + d[t[0]][t[1]])
        groups[u, v, w, d[w][z]-d[v][z]].append(z)
    (a, b, c, r), tail = max(groups.items(), key=lambda e: len(e[1]))
    rows = embed(d, tail)
    rows.extend(d[x] for x in set(rest)-set(tail))
    rows.append([max(-x, d[b][c]-d[a][b]-z) for x,z in zip(d[a], d[c])])
    rows.append([max(-z, -r-y) for y,z in zip(d[b], d[c])])
    return rows


def check(d):
    n = len(d)
    rows = embed(d, list(range(n)))
    verify(d, rows)
    m = 2*max(map(max,d))+1
    k = 0
    while threshold(m, k+1) <= n:
        k += 1
    assert len(rows) <= n-k-1


def metric(n, edges):
    d = [[0 if i == j else n for j in range(n)] for i in range(n)]
    for i, j in edges:
        d[i][j] = d[j][i] = 1
    for row in d:
        for x, a in enumerate(d):
            via = row[x]
            for y, b in enumerate(row):
                a[y] = min(a[y], via+b)
    return d if max(map(max,d)) < n else None


def multipartite(parts):
    labels = [(j, i) for j, s in enumerate(parts) for i in range(s)]
    rows = []
    count = parts.count(1)
    for j, size in enumerate(parts):
        for bit in range((size-1).bit_length()):
            rows.append([0 if h != j else 2*((i >> bit) & 1)-1 for h,i in labels])
    for bit in range((max(1,count)-1).bit_length()):
        rows.append([((h >> bit) & 1) if parts[h] == 1 else 0 for h,_ in labels])
    d = [[0 if x == y else 2 if x[0] == y[0] else 1 for x in labels] for y in labels]
    verify(d, rows)
    return len(rows)


if __name__ == "__main__":
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            d = metric(n, (e for i,e in enumerate(pairs) if mask & (1 << i)))
            if d is not None:
                check(d)
    rng = Random(1995)
    for n in [12, 32, 96]:
        for p in [0, 0.1, 0.5, 1]:
            edges = {(i-1, i) for i in range(1, n)}
            edges.update(e for e in combinations(range(n), 2) if rng.random() < p)
            check(metric(n, edges))
    check([[int(i != j) for i in range(128)] for j in range(128)])
    for n in range(4, 65):
        parts = [3]*(n//3) + ([n%3] if n%3 else [])
        assert multipartite(parts) == 2*n//3
    multipartite([1,1,1,1,1,2,3,7])
    print("Profile recursion and multipartite distances passed.")
