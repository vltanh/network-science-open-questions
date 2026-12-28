"""Run with Python 3.11 or later. Check both maximalities by independent searches."""
from collections import deque
from itertools import combinations, product
from math import inf


def graph(labels, edges):
    adj = {x: set() for x in labels}
    for x, y in edges:
        adj[x].add(y)
        adj[y].add(x)
    return adj


def distances(adj, labels, start):
    found = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in adj[x] & labels:
            if y not in found:
                found[y] = found[x] + 1
                queue.append(y)
    return found


def diameter(adj, labels, ambient=False):
    allowed = set(adj) if ambient else labels
    return max(distances(adj, allowed, x).get(y, inf) for x in labels for y in labels)


def exhaustive(order):
    labels = frozenset(range(order))
    subsets = [frozenset(s) for k in range(1, order+1)
               for s in combinations(labels, k)]
    supersets = {s: [u for u in subsets if s < u] for s in subsets}
    edges = list(combinations(labels, 2))
    for bits in product((0, 1), repeat=len(edges)):
        adj = graph(labels, [e for e, keep in zip(edges, bits) if keep])
        inside = {s: diameter(adj, s) for s in subsets}
        outside = {s: diameter(adj, s, True) for s in subsets}
        for s in subsets:
            bigger = supersets[s]
            next_d = min((outside[u] for u in bigger), default=inf)
            next_D = min((inside[u] for u in bigger), default=inf)
            boundary = any(adj[x] - s for x in s)
            d, D = outside[s], inside[s]
            for n in range(1, order + 2):
                for m in range(n, order + 2):
                    clan = d <= n < next_d and D <= m < next_D
                    if not boundary:
                        assert clan == (D <= n)
                    elif clan:
                        assert (m, n) == (D, d)
                        assert m == n or n < m <= 2*n-2


def cooperative_extension():
    # A maximal ambient 2-clique with induced diameter 3.
    base = set(product(range(3), repeat=3))
    adj = graph(base, ((u, v) for u, v in combinations(base, 2)
                       if sum(a != b for a, b in zip(u, v)) == 1))
    extras = {p for p in combinations(sorted(base), 2)
              if all(a != b for a, b in zip(*p))}
    for p in extras:
        adj[p] = set(p)
        for w in p:
            adj[w].add(p)
    assert diameter(adj, base) == 3 and diameter(adj, base, True) == 2
    for p in extras:
        assert max(distances(adj, set(adj), p)[u] for u in base) > 2
        assert max(distances(adj, base | {p}, p)[u] for u in base) > 3
    star = {p for p in extras if (0, 0, 0) in p}
    assert star and diameter(adj, base | star) == 3


def check_profiles():
    for n in range(2, 11):
        for x, y in product(range(2*n + 1), repeat=2):
            if abs(x-y) <= n:
                upper = [min(x+i, y+n-i) for i in range(n+1)]
                lower = [max(0, x-i, y-n+i) for i in range(n+1)]
                for seq in (upper, lower):
                    assert (seq[0], seq[-1]) == (x, y)
                    assert all(abs(a-b) <= 1 for a, b in zip(seq, seq[1:]))
            for bits in product((0, 1), repeat=n-1):
                if all(bits):
                    continue
                keep = (1, *bits, 1)
                seq = [x+i if all(keep[:i+1]) else y+n-i for i in range(n+1)]
                assert (seq[0], seq[-1]) == (x, y)
                for i in range(n):
                    if keep[i] and keep[i+1]:
                        assert abs(seq[i+1]-seq[i]) <= 1


def check_ranges():
    for n in range(2, 36):
        for m in range(n, 2*n-1):
            assert n + 2*(n//2) > m
            assert 2*n-1 >= m+1
            for t in range(m+1):
                for gap in range(t+1):
                    for h in (m-gap, m):
                        val = min(h, max(n, m-t+gap))
                        assert m-t <= val <= m
                        if gap < n:
                            assert m-n <= val <= m-t+n
                        if h == m:
                            assert n <= val
                            if gap == t:
                                assert val == m


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")
    for order in range(1, 6):
        exhaustive(order)
    cooperative_extension()
    check_profiles()
    check_ranges()
    print("Graph enumeration, simultaneous addition, profiles and ranges passed.")
