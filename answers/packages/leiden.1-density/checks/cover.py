"""Check CPM transfers and cover bounds by exact enumeration and hand-built instances."""
from itertools import combinations


def partitions(n):
    if n == 0:
        yield ()
        return
    v = 1 << (n - 1)
    for old in partitions(n - 1):
        yield (*old, v)
        for i, block in enumerate(old):
            yield (*old[:i], block | v, *old[i+1:])


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def moves(p):
    for c in p:
        s = c
        while s:
            left = tuple(t if t != c else c ^ s for t in p if t != s)
            yield s, True, (*left, s)
            for d in p:
                if c != d:
                    yield s, False, tuple(t | s if t == d else t for t in left)
            s = (s - 1) & c


def graph(n, edges):
    adj = [0] * n
    for u, v in edges:
        assert u != v
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def capacities(adj, a, b):
    def value(c):
        d = sum((adj[v] & c).bit_count() for v in members(c))
        return (b * d - a * c.bit_count() * (c.bit_count() - 1)) // 2
    return [value(c) for c in range(1 << len(adj))]


def inspect(adj, a, b, p, changes, scores, require=False):
    # Scores are scaled by b. The vector y is twice the fractional cover.
    q = sum(scores[c] for c in p)
    stable = True
    for s, split, alt in changes:
        if sum(scores[c] for c in alt) > q:
            stable = False
            if split or s.bit_count() == 1:
                assert not require
                return None
    assert stable or not require
    n = len(adj)
    y = [0] * n
    for c in p:
        if c.bit_count() == 1:
            continue
        for v in members(c):
            t = b * (adj[v] & c).bit_count() - a * (c.bit_count() - 1)
            y[v] = 1 if t < b - a else 2
        assert (b-a) * sum(y[v] for v in members(c)) <= 4 * scores[c]
        assert 2*sum((adj[v] & c).bit_count() * (y[v]-1)
                   for v in members(c)) >= sum(y[v] for v in members(c))
    degree = [t.bit_count() for t in adj]
    m = sum(degree) // 2
    assert all(y[u] + y[v] >= 2 for u in range(n) for v in members(adj[u]))
    assert (b-a) * sum(y) <= 4*q
    assert 4*m <= sum((2*d-1)*z for d,z in zip(degree,y))
    assert (b-a)*m <= (2*max(1, *degree)-1)*q
    return q, stable


def small():
    for n in range(1,6):
        all_parts = [(p,tuple(moves(p))) for p in partitions(n)]
        pairs = list(combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            adj = graph(n, [pairs[i] for i in members(bits)])
            for a,b in [(1,10),(1,3),(2,5),(1,2),(3,5),(2,3),(9,10)]:
                scores = capacities(adj, a, b)
                best = max(sum(scores[c] for c in p) for p,_ in all_parts)
                witnessed = False
                for p,changes in all_parts:
                    result = inspect(adj, a, b, p, changes, scores)
                    if result is not None and result[1] and result[0] == best:
                        witnessed = True
                assert witnessed


def examples():
    for d in range(1,9):
        neighbors = [(0,1)] + [(v % 2,v) for v in range(2, 2*d)]
        p = (3, *(1 << i for i in range(2,2*d)))
        adj = graph(2*d, neighbors)
        for a,b in [(1,2),(2,3),(99,100)]:
            q,_ = inspect(adj, a, b, p, moves(p), capacities(adj,a,b), True)
            assert q == b-a and len(neighbors) == 2*d-1
            if d > 1:
                assert 0 in members(adj[2]) and 1 in members(adj[3])
    # Weaken node optimality to absence of improving whole-block merges.
    # The nonsingleton block induces a path. Each vertex has a private neighbor.
    # Each endpoint has a further private neighbor.
    edges = [(0,1),(1,2),(0,3),(1,4),(2,5),(0,6),(2,7)]
    adj = graph(8, edges)
    p = (7,8,16,32,64,128)
    scores = capacities(adj,1,2)
    q = sum(scores[c] for c in p)
    assert all(sum(scores[c] for c in alt) <= q for s,split,alt in moves(p)
               if split or s in p)
    assert inspect(adj,1,2,p,moves(p),scores) is None
    assert q == 1 and len(edges) > (2*3-1)*q
    # The disjoint private edges force every fractional cover to weigh at least 3.
    assert all((i,i+3) in edges for i in range(3)) and 3 > 2*q


if __name__ == "__main__":
    small()
    examples()
    print("Exact transfers, cover certificates, sharp examples and boundaries pass.")
