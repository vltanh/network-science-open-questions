"""Exact labelled skeleton enumeration, fixed supports and independent counts."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations_with_replacement
from math import comb, factorial, prod


def product(a, b, limit):
    c = [Q(0)] * (limit + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:limit+1-i]):
                c[i+j] += x*y
    return c


def power(a, n, limit):
    p = [Q(1)] + [Q(0)] * limit
    for _ in range(n):
        p = product(p, a, limit)
    return p


def coefficients(limit):
    packet = [Q((-1)**i, i+1) for i in range(limit+1)]
    ghost = [Q(1)]
    inverse = [Q(1)]
    for i in range(1, limit+1):
        ghost.append(-ghost[-1] * Q(2*i-1, 2*i))
        inverse.append(-sum(inverse[j]*packet[i-j] for j in range(i)))
        assert inverse[i]*(-1)**i < 0
    mark = product(packet, ghost, limit)
    mark[0] -= 1
    return packet, inverse, mark


@cache
def mass(r, k, q):
    limit = r+1-k
    packet, inverse, mark = coefficients(limit)
    f = product(inverse, power(packet, k, limit), limit)
    return product(f, power(mark, q, limit), limit)[limit]


def connected(n, edges):
    seen = {0}
    while True:
        count = len(seen)
        for a, b in edges:
            if a in seen or b in seen:
                seen.update((a, b))
        if len(seen) == count:
            return count == n


def matrices(degrees, i=0):
    """Upper triangle with prescribed degrees, each loop using two ends."""
    if i == len(degrees):
        yield ()
        return
    for loops in range(degrees[i]//2 + 1):
        for row in combinations_with_replacement(range(i+1, len(degrees)),
                                                 degrees[i]-2*loops):
            residual = list(degrees)
            for j in row:
                residual[j] -= 1
            if min(residual) < 0:
                continue
            edges = ((i, i),)*loops + tuple((i, j) for j in row)
            for tail in matrices(residual, i+1):
                yield edges + tail


@cache
def shapes(k, q, n):
    """Connected labelled skeletons with the first q vertices marked."""
    degrees = [1 if i < q else 3 for i in range(n)]
    if n == 1 and q == 1:
        degrees[0] = 0
    extra = 2 * (n+k-1) - sum(degrees)
    result = Counter()
    if extra < 0:
        return result
    for split in combinations_with_replacement(range(n), extra):
        d = degrees.copy()
        for i in split:
            d[i] += 1
        for edges in matrices(d):
            if connected(n, edges):
                matrix = Counter(edges)
                loops = sum(x == y for x, y in edges)
                repeats = tuple(sorted(m for (x, y), m in matrix.items()
                                       if x != y and m > 1))
                weight = Q(comb(n, q), factorial(n) * 2**loops *
                           prod(factorial(m) for m in matrix.values()))
                result[loops, repeats] += weight
    return result


def direct(r):
    """Original reduced kernels with all simplicity penalties in x = 1+zeta."""
    limit = 4*r+2
    p = [Q(0)]*(limit+1)
    for n in range(1, 2*r+1):
        for (loops, repeats), w in shapes(r+1, 0, n).items():
            d = 2*r+2 - 2*loops - sum(repeats)
            assert d >= 0
            u = n + 2*loops + sum(m-1 for m in repeats)
            term = power([-1, 1], u, limit)
            for m in repeats:
                term = product(term, [m-1, 1], limit)
            assert all(x == 0 for x in term[limit-d+1:])
            for i in range(limit-d+1):
                p[i+d] += w * term[i]
    assert all(x == 0 for x in p[:r])
    return p[r:]


def marked(r):
    """Numerator in zeta from marked skeletons and the unmarked tree."""
    limit = 3*r+2
    p = [Q(0)]*(limit+1)
    p[1], p[2] = mass(r, 0, 0), mass(r, 0, 0)/2
    assert mass(r, 1, 0) == 0
    for k in range(r+2):
        for q in range(r+2-k):
            if k < 2 and not q:
                continue
            scalar = mass(r, k, q)
            tree = 0
            for n in range(max(q, 1), max(1, 2*(k+q)-2)+1):
                weight = sum(shapes(k, q, n).values(), Q(0))
                tree += (-1)**n * weight
                assert n+k+1 <= limit
                for i in range(k+2):
                    p[n+i] += scalar * weight * comb(k+1, i)
            if k == 0:
                assert tree == Q((-1)**q, q)
    return p


@cache
def connected_simple(n, m):
    """Split off the component containing the first label."""
    total = comb(comb(n, 2), m)
    if not total or m < n-1:
        return 0
    return total - sum(comb(n-1, i-1) * connected_simple(i, j) *
                       comb(comb(n-i, 2), m-j)
                       for i in range(1, n) for j in range(i-1, m+1))


def from_trees(n, p):
    """Recover labelled counts from powers of T by Lagrange inversion."""
    value = Q(0)
    for i, c in enumerate(p):
        if c:
            assert i >= 3
            for j in range(i, n+1):
                value += c*comb(j-3, i-3)*Q(j*n**(n-j), n*factorial(n-j))
    return value * factorial(n)


def supports():
    for n in range(1, 8):
        for r in range(1, 7):
            N = n+r
            half = [Q(1, 2**i*factorial(i)) for i in range(N+1)]
            loops = power(half, n, N)
            edge = [0] + [Q(1, factorial(i)) for i in range(1, N+1)]
            for e in range(n-1, min(N+1, comb(n, 2))+1):
                active = product(loops, power(edge, e, N), N)
                observed = sum(active[n+k-1] * sum(comb(n, q)*mass(r, k, q)
                               for q in range(r+2-k)) for k in range(r+2))
                assert observed == (e == N)


def verify():
    supports()
    coefficients(60)
    for r in range(1, 4):
        p = marked(r)
        shifted = [sum(c*comb(i, j)*(-1)**(i-j) for i, c in enumerate(p) if i >= j)
                   for j in range(len(p))]
        assert shifted == direct(r)
        assert shifted[0] == -mass(r, 0, 0)/2
        assert shifted[1] == sum(Q((-1)**q, q)*mass(r, 0, q) for q in range(1, r+2))
        for n in range(1, 22):
            assert from_trees(n, p) == connected_simple(n, n+r)
        print(f"r = {r}, descending nonzero numerator terms", *(x for x in p[::-1] if x))
    assert marked(1)[4:] == [Q(1, 4), Q(5, 24)]
    assert marked(2)[4:] == [Q(1, 24), Q(3, 4), Q(73, 48), Q(55, 48), Q(5, 16)]


if __name__ == "__main__":
    verify()
