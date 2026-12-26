"""Exact distance sums from edge lists, including every labeled tree through order six."""

from collections import Counter, deque
from fractions import Fraction
from itertools import product


def measure(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    rows = []
    for root in range(n):
        queue = deque([root])
        d = {root: 0}
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in d:
                    d[v] = 1 + d[u]
                    queue.append(v)
        assert len(d) == n
        rows.append([d[v] for v in range(n)])
    s = list(map(sum, rows))
    beta = sum(Fraction(1, t) for t in s)
    return adj, rows, s, beta


def family(m):
    r = m + 4
    n = 8*r + 9
    x, w, z = 0, 1, 2
    edges = [(x, w)] + [(w, i) for i in range(3, 4*r+5)]
    for i in range(4):
        u = 4*r + 5 + i
        edges.append((x, u))
        edges.extend((u, 4*r+9+i*r+j) for j in range(r))
    assert len(edges) + 1 == n - 1
    adj, d, s, beta = measure(n, edges + [(z, w)])
    adj2, d2, t, beta2 = measure(n, edges + [(z, x)])
    assert adj[z] == {w} and adj2[z] == {x}
    assert max(map(max, d)) == max(map(max, d2)) == 4
    assert d[x][w] == d[z][w] == 1 and d[x][z] == 2
    a, b, c, h, k = 16*r+11, 16*r+12, 24*r+19, 22*r+18, 30*r+25
    assert s == [a, b] + [c]*(4*r+3) + [h]*4 + [k]*(4*r)
    assert t == [a-1, b+1, c-2] + [c+1]*(4*r+2) + [h-1]*4 + [k-1]*(4*r)
    assert min(s[1:]) > s[0] and min(t[1:]) > t[0]
    assert beta2 < beta
    return beta2 - beta


def decode(word):
    n = len(word) + 2
    count = Counter(word)
    leaves = set(range(n)) - set(word)
    edges = set()
    for u in word:
        v = min(leaves)
        edges.add((u, v))
        leaves.remove(v)
        count[u] -= 1
        if not count[u]:
            leaves.add(u)
    edges.add(tuple(leaves))
    return edges


def exhaustive(n):
    for word in product(range(n), repeat=n-2):
        edges = decode(word)
        adj, d, s, old = measure(n, edges)
        for z, w in edges | {(v, u) for u, v in edges}:
            for x in range(n):
                if x == z or x in adj[z] or d[x][w] > d[x][z]:
                    continue
                short = s[x] == min(s) and max(map(max, d)) <= 3
                leaf = adj[z] == {w}
                if not short and not leaf:
                    continue
                moved = (edges - {(z, w), (w, z)}) | {(x, z)}
                _, _, t, new = measure(n, moved)
                if short:
                    assert new > old
                if leaf:
                    assert t[z] == s[x] + n - 2 - d[x][w]
                    for v in range(n):
                        if v != z:
                            assert t[v] == s[v] + d[v][x] - d[v][w]
                    if (x in adj[w] and all(adj[v] == {w} for v in adj[w] - {x})
                            and s[x] <= s[w] and len(adj[w]) <= len(adj[x]) + s[w] - s[x] + 2):
                        assert new > old


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so Python checks assertions.")
    assert family(0) == Fraction(-11764075231, 194611592567700)
    for m in (1, 2, 3, 4, 10, 20, 50):
        family(m)
    for order in range(2, 7):
        exhaustive(order)
    print("Tree and switch checks passed.")
