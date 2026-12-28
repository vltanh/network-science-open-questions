"""Exact enumeration, inverse contractions and independent series calculations."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations
from math import comb, factorial as fact, prod


def degrees(g):
    return list(map(sum, zip(*g))), list(map(sum, g))


def strong(g):
    n = len(g)
    reach = [
        (1 << i) | sum(1 << j for j in range(n) if g[i][j])
        for i in range(n)
    ]
    for k in range(n):
        for i in range(n):
            if reach[i] & (1 << k):
                reach[i] |= reach[k]
    return n > 0 and all(v == (1 << n) - 1 for v in reach)


def reduced(g):
    return all(min(a, b) > 0 and a+b >= 3 for a, b in zip(*degrees(g)))


def kernels(r, n):
    """List the labelled matrices without using the expansion bijection."""
    for entries in combinations_with_replacement(range(n*n), n+r):
        g = [[0]*n for _ in range(n)]
        for t in entries:
            g[t // n][t % n] += 1
        if reduced(g) and strong(g):
            yield tuple(map(tuple, g))


def classes(g):
    a, b = degrees(g)
    mixed = [i for i in range(len(g)) if min(a[i], b[i]) >= 2]
    forced = {
        i: j for i, row in enumerate(g) if b[i] == 1
        for j, v in enumerate(row) if v and a[j] == 1
    }
    assert len(set(forced.values())) == len(forced)
    assert not (set(forced) & set(forced.values()))
    anchors = sorted([*mixed, *forced])
    return mixed, forced, anchors


def expand(g, x, y):
    n = len(g)
    labels = [i for i in range(n+1) if i != y]
    e = [[0]*(n+1) for _ in range(n+1)]
    for i in range(n):
        for j in range(n):
            e[y if i == x else labels[i]][labels[j]] = g[i][j]
    e[labels[x]][y] = 1
    return tuple(map(tuple, e))


def contract(g, x, y):
    labels = [i for i in range(len(g)) if i != y]
    return tuple(tuple(g[y if i == x else i][j] for j in labels) for i in labels)


def canonical(g):
    return min(tuple(tuple(g[i][j] for j in p) for i in p)
               for p in permutations(range(len(g))))


def weight(g):
    return Q(1, prod(fact(x) for row in g for x in row))


def core(g, choose):
    while True:
        _, pairs, _ = classes(g)
        if not pairs:
            return canonical(g)
        x = choose(pairs)
        y = pairs[x]
        h = contract(g, x, y)
        assert expand(h, x - (x > y), y) == g
        assert reduced(h) and strong(h) and weight(h) == weight(g)
        assert len(classes(h)[1]) == len(pairs)-1
        g = h


def enumerate_orders(r):
    total = [Q(0)] * (2*r+1)
    high = total.copy()
    conditional = defaultdict(lambda: defaultdict(Q))
    for n in range(1, 2*r+1):
        for g in kernels(r, n):
            w = weight(g) / fact(n)
            total[n] += w
            mixed, forced, anchors = classes(g)
            x = anchors[0]
            if x in mixed:
                high[n] += w
                for y in range(n+1):
                    h = expand(g, x, y)
                    assert weight(h) == weight(g) and strong(h) and reduced(h)
                    _, pairs, shifted = classes(h)
                    assert shifted == [i + (i >= y) for i in anchors]
                    assert pairs[shifted[0]] == y
                    assert contract(h, shifted[0], y) == g
            else:
                y = forced[x]
                h = contract(g, x, y)
                mx, _, ax = classes(h)
                assert ax[0] == x - (x > y) and ax[0] in mx
            c = core(g, min)
            assert core(g, max) == c
            assert n == len(c) + len(forced)
            assert len(mixed) + len(forced) == len(classes(c)[0])
            conditional[c][len(forced)] += w
        assert total[n] == high[n] + high[n-1]
    for c, row in conditional.items():
        h = len(classes(c)[0])
        assert h > 0
        assert dict(row) == {i: row[0]*comb(h, i) for i in range(h+1)}
    assert sum(total[1::2]) == sum(total[2::2]) > 0
    return total, high


def strong_series(n):
    """Evaluate the bivariate formula of Dovgal et al., Remark 3.13."""
    # Arrays use ordinary coefficients of z^i w^j through z^(2n+1) w^(3n+1).
    d = 3*n + 1
    zero = [Q(0)] * (d+1)
    unit = [Q(1), *zero[1:]]

    def add_product(out, x, y, scale):
        for i, xi in enumerate(x):
            if xi:
                for j, yj in enumerate(y[:d+1-i]):
                    if yj:
                        out[i+j] += scale * xi * yj

    m = [unit]
    reciprocal = [unit]
    hadamard = [unit]
    negative_log = [zero]
    for i in range(1, 2*n+2):
        m.append([Q(i**(2*j), 2**j * fact(j) * fact(i)) for j in range(d+1)])
        inv = zero.copy()
        for k in range(1, i+1):
            add_product(inv, m[k], reciprocal[i-k], -1)
        reciprocal.append(inv)
        h = zero.copy()
        add_product(h, m[i], inv, fact(i))
        hadamard.append(h)
        # H times the derivative of -log H equals -H'.
        ell = [-x for x in h]
        for k in range(1, i):
            add_product(ell, negative_log[k], hadamard[i-k], Q(-k, i))
        negative_log.append(ell)
    return negative_log


def recover(series, r):
    """Invert the kernel substitution in increasing order."""
    b, high = [Q(0)], [Q(0)]
    for n in range(1, 2*r+2):
        m = series[n][n+r]
        b.append(m - sum(comb(n+r-1, i+r-1)*b[i] for i in range(1, n)))
        high.append(b[-1] - high[-1])
        assert (b[-1] > 0) == (n <= 2*r)
        assert (high[-1] > 0) == (n < 2*r)
        assert m == sum(high[i]*comb(n+r, i+r) for i in range(1, n+1))
    assert b[-1] == high[-1] == high[-2] == 0
    assert sum(b[1::2]) == sum(b[2::2])
    assert high[1] == Q(1, fact(r+1))
    return b[:-1], high[:-1]


def examples(r):
    for n in range(1, 2*r):
        k = min(n, r)
        g = [[int(j == (i+1) % k) + int(i == j) for j in range(k)] for i in range(k)]
        g[0][0] += r-k
        g = tuple(map(tuple, g))
        while len(g) < n:
            g = expand(g, 2*r-len(g)-1, len(g))
        mixed, _, anchors = classes(g)
        assert anchors[0] == 0 and 0 in mixed
        assert strong(g) and reduced(g) and sum(map(sum, g)) == n+r


def main():
    series = strong_series(8)
    for r in range(1, 9):
        b, high = recover(series, r)
        if r <= 2:
            assert (b, high) == enumerate_orders(r)
        if r <= 5:
            print(r, *high[-2:0:-1])
        if r == 3:
            assert high[-2:0:-1] == [Q(275, 12), Q(427, 12), Q(391, 24), Q(13, 6), Q(1, 24)]
    for r in (1, 2, 3, 9, 17):
        examples(r)


if __name__ == "__main__":
    main()
