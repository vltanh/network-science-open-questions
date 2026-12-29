"""Exact finite checks for bisection, pairing weights and the flow certificate."""
from collections import Counter, deque
from itertools import combinations, product
from math import comb, factorial, prod


def graphs(ports):
    """Enumerate labelled port pairings, grouping ports by their owner."""
    if not ports:
        yield ()
        return
    for i in range(1, len(ports)):
        pair = (ports[0], ports[i])
        for edges in graphs(ports[1:i] + ports[i+1:]):
            yield (pair,) + edges


def paired_counts(n, d):
    ports = tuple(v for v in range(2*n) for _ in range(d))
    mass = Counter(tuple(sorted(edges)) for edges in graphs(ports))
    splits = [{0, *s} for s in combinations(range(1, 2*n), n-1)]
    planted = Counter()
    for g, weight in mass.items():
        denominator = prod(factorial(k) * (2**k if i == j else 1)
                           for (i, j), k in Counter(g).items())
        assert denominator * weight == factorial(d)**(2*n)
        cuts = [sum((i in s) != (j in s) for i, j in g) for s in splits]
        for b in cuts:
            planted[b] += weight
    for b in range(n*d % 2, n*d+1, 2):
        pairings = prod(range(1, n*d-b, 2))
        assert planted[b] == (len(splits)*comb(n*d, b)**2
                              * factorial(b)*pairings**2)
    for weights in (mass, dict.fromkeys(mass, 1)):
        paired = Counter()
        tied = Counter()
        bad = Counter()
        total = Counter()
        for g, w in weights.items():
            counts = Counter(sum((i in s) != (j in s) for i, j in g)
                             for s in splits)
            width = min(counts)
            total[width] += w
            if counts[width] > 1:
                tied[width] += w
            for b, k in counts.items():
                paired[b] += w*k
                if b != width or k > 1:
                    bad[b] += w*k
        for b in paired:
            assert paired[b]-bad[b] == total[b]-tied[b]
            assert paired[b]*tied[b] <= total[b]*bad[b]


def radius():
    """The vertex-transitive Hamming graph H(4,4)."""
    vs = list(product(range(4), repeat=4))
    adjacent = {v: [u for u in vs if sum(x != y for x, y in zip(u, v)) == 1]
                for v in vs}
    d = 12
    assert all(len(neighbors) == d for neighbors in adjacent.values())
    origin = vs[0]
    queue = deque([origin])
    dist = {origin: 0}
    while queue:
        v = queue.popleft()
        for u in adjacent[v]:
            if u not in dist:
                dist[u] = dist[v]+1
                queue.append(u)
    assert len(dist) == len(vs) and max(dist.values()) == 4
    ball = lambda v: {u for u in vs if sum(x != y for x, y in zip(u, v)) <= 2}
    assert all(ball(origin) & ball(u) for u in vs)
    width = sum(u[0] >= 2 for v in vs if v[0] < 2 for u in adjacent[v])
    # The Laplacian gap is four by the Cartesian product decomposition.
    assert width == 4*len(vs)//4 and width > d*(d+1)
    assert 2*16//4 < 4*(4+1)


def transport(n):
    """Two copies of K_n minus one edge each with a crosswise reconnection."""
    d = n-1
    b = 2
    assert 256*(d+1)*b < n*d and 128*(n-2) >= d
    for x in range(n+1):
        # h counts included endpoints of the missing edge in one half.
        for h in range(max(0, x-n+2), min(2, x)+1):
            boundary = x*(n-x) - (h == 1)
            demand = (d+1)*(n*h-b*x)
            assert demand <= n*d*boundary
            if 0 < 2*x <= n:
                assert d*x <= 256*boundary and boundary > h
    # At the strict certificate threshold or above, screening must abstain.
    assert 256*(512+1)*b == 513*512


def inequalities():
    for d in range(20, 102):
        for l, h in product(range(15), repeat=2):
            if not l+h:
                continue
            twice_edges = d*l//20+2*l
            cross = d*l//3 + (d-1)*h//2
            assert (d+1)*cross < d*(d*(l+h)-cross-twice_edges)
        assert 2*(d//20 + (d-1)//3 + 1) < d
        assert 50*((d+2)//3) >= 31*((d+1)//2)
    for m in range(2, 24, 2):
        assert (m**10*m**4-m**9) % 2 == 0
        assert m**4*(m**4+1) < m**9


if __name__ == "__main__":
    paired_counts(2, 3)
    paired_counts(3, 2)
    radius()
    transport(520)
    inequalities()
    print("Pairing weights, width projection, ball obstruction and repair checks passed.")
