"""Exact finite checks of the cut tests, multiplicity transfer and fallback."""

from itertools import combinations, product
from random import Random


def members(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit


def subsets(x, size):
    for batch in combinations(members(x), size):
        yield sum(1 << i for i in batch)


def bisect(n):
    for a in subsets((1 << n)-1, n//2):
        if a & 1:
            yield a


def adj(n, edges):
    g = [0]*n
    for i, j in edges:
        g[i] |= 1 << j
        g[j] |= 1 << i
    return g


def contacts(g, a, b):
    return sum((g[i] & b).bit_count() for i in members(a))


def width(g, a):
    return contacts(g, a, ~a)


def ranked(g):
    w = max(range(len(g)), key=lambda i: g[i].bit_count())
    idx = sorted(range(len(g)), key=lambda i: (g[w] & g[i]).bit_count())
    return sum(1 << i for i in idx[:len(g)//2])


def certificates(g, a):
    """Integer comparisons with D equal to the tolerance times m squared."""
    m = len(g)//2
    b = (1 << (2*m))-1-a

    def bounds(x, y):
        deg = [(g[i] & y).bit_count() for i in members(x)]
        codeg = max((g[i] & g[j] & y).bit_count()
                    for i, j in combinations(members(x), 2))
        return min(deg), max(deg), codeg

    u, _, au = bounds(a, a)
    v, _, av = bounds(b, b)
    s, t, ax = bounds(a, b)
    h, j, ay = bounds(b, a)
    p, q = min(s, h), max(t, j)
    d = max(m, m*au-u*u, m*av-v*v, m*max(ax, ay)-p*p)
    small, large = u+v-2*q, u+v-2*p
    k1 = (small+3)//2
    k = min(2*k1, m)
    value = k*(2*m-k)*large
    target = (28*m*m)**2*d
    overlap = k > 0 and large > 0 and (
        value**2 > target or (value**2 == target and 2*k1 > m))
    gain = small-2*(q-p)
    return overlap, gain > 0 and gain**2 > 128*d


def check_rectangles():
    for rows in product(range(8), repeat=3):
        u = min(x.bit_count() for x in rows)
        c = max((x & y).bit_count() for x, y in combinations(rows, 2))
        d = max(3, 3*c-u*u)
        for s, t in product(range(8), repeat=2):
            k, h = s.bit_count(), t.bit_count()
            # z is three times the raw excess and d is nine times the tolerance.
            z = 3*contacts(rows, s, t)-u*k*h
            assert z*z <= h*(27*k+3*k*k*d)
            assert z*z <= 18*d*max(k, h)**2


def check_transfer():
    # At separation 1/6 the odds 2 and 1/4 give tilt 2^(X-2Y).
    for n in (4, 6):
        all_pairs = list(combinations(range(n), 2))
        cuts = list(bisect(n))
        a = cuts[0]
        total = pairs = unique = tilted = 0
        for mask in range(1 << len(all_pairs)):
            g = adj(n, (all_pairs[i] for i in members(mask)))
            widths = [width(g, c) for c in cuts]
            edges = mask.bit_count()
            count = sum(3*y <= edges for y in widths)
            pairs += count
            total += int(count > 0)
            unique += int(count > 0 and widths.count(min(widths)) == 1)
            y = width(g, a)
            x = edges-y
            if x >= 2*y:
                tilted += (2**x * 4**(n*n//4-y)) >> (x-2*y)
        assert 0 < unique < total < pairs
        assert tilted*len(cuts) == pairs*4**(n*n//4)


def exchanges(n, c, r):
    other = ((1 << n)-1) ^ c
    for k in range(min(n//2, r)+1):
        for x in subsets(c, k):
            for y in subsets(other, k):
                yield c ^ x ^ y


def second(g, r):
    n = len(g)
    sample = (1 << r)-1
    best = (n*n+1, 0)
    for x in range(sample+1):
        order = sorted(range(r, n), key=lambda i: -(g[i] & x).bit_count())
        c = x + sum(1 << i for i in order[:n//2-x.bit_count()])
        for cut in exchanges(n, c, 2*r):
            best = min(best, (width(g, cut), cut))
    return best


def verify_second(g, cut, r):
    from fractions import Fraction
    n = len(g)
    if any(width(g, c) < width(g, cut) for c in exchanges(n, cut, r)):
        return False
    other = ((1 << n)-1) ^ cut

    def pieces(s):
        for k in range((r+1)//2, r+1):
            yield from subsets(s, k)

    def densities(a, b):
        for x in pieces(a):
            for y in pieces(b):
                if not x & y:
                    yield Fraction(contacts(g, x, y), x.bit_count()*y.bit_count())

    return (min(densities(cut, cut))+min(densities(other, other))
            > 2*max(densities(cut, other)))


def cliques(m):
    return adj(2*m, (e for s in (0, m) for e in combinations(range(s, s+m), 2)))


def check_inversion():
    # The binary adjacency rows describe a strict inversion with unique optimum.
    g = [946, 181, 634, 100, 999, 351, 316, 531, 113, 149]
    for i, row in enumerate(g):
        assert not (row >> i) & 1
        for j in range(len(g)):
            assert ((row >> j) & 1) == ((g[j] >> i) & 1)
    pivot = 4
    assert all(g[i].bit_count() < g[pivot].bit_count() for i in range(10) if i != pivot)
    best, runner_up = sorted((width(g, a), a) for a in bisect(10))[:2]
    cost, a = best
    assert cost == 9 < runner_up[0] and a == 659
    score = [(g[pivot] & row).bit_count() for row in g]
    assert min(score[i] for i in members(a)) < score[5] < score[pivot]
    assert (a >> pivot) & 1 and not (a >> 5) & 1
    assert width(g, ranked(g)) > cost
    assert second(g, 2)[0] == cost


def check_search():
    for m in (33, 34, 197, 198, 250):
        g = cliques(m)
        a = ranked(g)
        assert width(g, a) == 0
        assert certificates(g, a) == (m >= 198, m >= 34)
    assert verify_second(cliques(6), (1 << 6)-1, 2)
    assert not verify_second([0]*12, (1 << 6)-1, 2)
    rng = Random(191)
    inversion = False
    for n in (8, 10, 12):
        for _ in range(20):
            g = adj(n, (ij for ij in combinations(range(n), 2) if rng.randrange(2)))
            vals = [width(g, x) for x in bisect(n)]
            opt = min(vals)
            a = ranked(g)
            if width(g, a) > opt and vals.count(opt) == 1:
                inversion = True
                assert not any(certificates(g, a))
            # A reduced sample size exercises both verification outcomes.
            score, c = second(g, 1)
            if verify_second(g, c, 1):
                assert score == opt
            else:
                assert min(sum(((d >> i) ^ (d >> j)) & 1
                               for i, j in combinations(range(n), 2) if (g[i] >> j) & 1)
                           for d in bisect(n)) == opt
            assert second(g, 2)[0] == opt
    assert inversion


def check_blocks():
    for r in range(1, 30):
        for k in range(r, 3*r+4):
            parts = (k+r-1)//r
            assert parts*((r+1)//2) <= k <= parts*r


if __name__ == "__main__":
    check_rectangles()
    check_blocks()
    check_transfer()
    check_inversion()
    check_search()
    print("Rectangle, block, conditioning, ranking and certificate checks passed.")
