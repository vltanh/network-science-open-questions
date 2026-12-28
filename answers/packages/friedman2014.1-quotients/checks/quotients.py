"""Exact arithmetic checks for odd-involution quotients of bipartite LPS graphs."""

from collections import Counter
from itertools import product
from math import isqrt


def generators(p, q):
    i = next(z for z in range(q) if z*z % q == q-1)
    m = isqrt(p)
    even = [x for x in range(-m, m+1) if x % 2 == 0]
    labels = []
    for a in range(1, m+1, 2):
        for b, c, d in product(even, repeat=3):
            if a*a+b*b+c*c+d*d == p:
                labels.append(((a+i*b) % q, (c+i*d) % q, (-c+i*d) % q, (a-i*b) % q))
    assert len(labels) == p+1
    return labels


def graph(p, q):
    assert p % 4 == q % 4 == 1 and pow(p, (q-1)//2, q) == q-1
    labels = generators(p, q)
    units = [0]+[pow(x, -1, q) for x in range(1, q)]

    def step(x, s):
        # Multiply x by s on the right and by the involution [0,p;1,0] on the left.
        a, b, c, d = x
        e, f, g, h = s
        u = p*(c*e+d*g) % q
        v = p*(c*f+d*h) % q
        w = (a*e+b*g) % q
        z = (a*f+b*h) % q
        k = units[u or v]
        return u*k % q, v*k % q, w*k % q, z*k % q

    keys = [(1, 0, 0, 1)]
    indices = {keys[0]: 0}
    adj = []
    for x in keys:
        row = []
        for s in labels:
            y = step(x, s)
            if y not in indices:
                indices[y] = len(keys)
                keys.append(y)
            row.append(indices[y])
        assert len(set(row)) == p+1 and indices[x] not in row
        adj.append(row)
    assert len(adj) == q*(q*q-1)//2
    assert all(x in adj[y] for x, row in enumerate(adj) for y in row)
    return adj


def triples(m):
    """Count ordered signed triples of given squared norm."""
    if m < 0:
        return 0
    radius = isqrt(m)
    counts = Counter(x*x for x in range(-radius, radius+1))
    return sum(f*g*counts[m-u-v] for u, f in counts.items() for v, g in counts.items())


def primitive(p, q, length):
    norm = p**length
    count = 0
    for r in range(1, isqrt(norm-1)//q + 1, 2):
        assert (norm-(r*q)**2) % 4 == 0
        m = (norm-(r*q)**2)//4
        count += triples(m)
        if r % p == 0:
            assert m % (p*p) == 0
            count -= triples(m//(p*p))
    return count


def short_cycles(adj, g):
    """BFS from every root. Detect shorter cycles and count oriented girth walks."""
    seen = [-1]*len(adj)
    outer = [-1]*len(adj)
    counts = []
    for x in range(len(adj)):
        seen[x] = x
        ring = [(-1, x)]
        for _ in range(g//2):
            new = []
            for parent, u in ring:
                for y in adj[u]:
                    if y != parent:
                        assert seen[y] != x, (x, u, y)
                        seen[y] = x
                        new.append((u, y))
            ring = new
        for _, y in ring:
            outer[y] = x
        counts.append(sum(outer[z] == x for _, y in ring for z in adj[y]))
    assert sum(counts) > 0 and sum(counts) % (2*g) == 0
    return sum(counts), sum(bool(z) for z in counts)


def rank_from_moments(matrix):
    """Leading pivots by fraction-free elimination up to the first zero."""
    n = len(matrix)
    previous = 1
    for k in range(n):
        d = matrix[k][k]
        assert d >= 0
        if not d:
            return k
        for i in range(k+1, n):
            for j in range(k+1, n):
                v = d*matrix[i][j]-matrix[i][k]*matrix[k][j]
                matrix[i][j], rem = divmod(v, previous)
                assert rem == 0
        previous = d
    return n


def spectrum(adj, p, cap=68):
    """Certify the strict bound by positive definiteness on squared spectral values."""
    n = len(adj)
    v = [1]+[0]*(n-1)
    moments = []
    for i in range(2*cap):
        # Even closed-walk counts are constant at all roots, by the Cayley double cover.
        moments.append(n*sum(t*t for t in v) - (p+1)**(2*i))
        v = [sum(v[y] for y in row) for row in adj]
    k = rank_from_moments([[moments[i+j] for i in range(cap)] for j in range(cap)])
    assert 0 < k < cap
    test = [[4*p*moments[i+j]-moments[i+j+1] for i in range(k)] for j in range(k)]
    assert rank_from_moments(test) == k
    return k


def check(p, q, expected_girth):
    adj = graph(p, q)
    first = 1
    while p**first <= q*q:
        first += 2
    g = first if primitive(p, q, first) else first+2
    assert g == expected_girth
    rooted, marked = short_cycles(adj, g)
    assert rooted == (q+1)*primitive(p, q, g)
    print(f"p={p}, q={q}, N={len(adj)}, girth={g}, cycles={rooted//(2*g)}, "
          f"vertices on shortest cycles={marked}", flush=True)
    if q <= 17:
        k = spectrum(adj, p)
        print(f"Strict spectral bound certified on {k} distinct nonconstant squares.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    check(5, 13, 5)
    check(5, 17, 5)
    check(5, 37, 7)
    check(17, 29, 3)
