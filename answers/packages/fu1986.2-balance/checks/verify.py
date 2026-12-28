"""Finite replica sums, nearest-layer transport and pressure comparisons."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, exp, fsum, log, sqrt


def central(n):
    return Q(comb(n, n // 2), 2**n)


def column_check(k, n, values):
    """Adjoin a uniform suffix by independent binomial counts in each row."""
    cols = list(product((-1, 1), repeat=k))
    table = dict(zip(cols, values + values[::-1] if k else values, strict=True))
    mean = Q(sum(table.values()), len(cols))
    coeff = {(0,) * k: 1}
    mixed = []
    for i in range(n + 1):
        r = n - i
        total = 0
        nxt = defaultdict(int)
        for a, c in coeff.items():
            if all(abs(j) <= r for j in a):
                ways = 1
                for j in a:
                    ways *= comb(r, (r - j) // 2)
                total += c * ways
            if r:
                for v, weight in table.items():
                    if weight:
                        nxt[tuple(x + y for x, y in zip(a, v))] += c * weight
        mixed.append(total * mean**r)
        coeff = nxt
    full = sum(table.values())**n
    assert mixed[0] == central(n)**k * full <= mixed[-1]
    if n:
        assert mixed[0] == mixed[1] <= mixed[2]
    for i in range(0, n - 2, 2):
        assert mixed[i] + mixed[i+4] >= 2 * mixed[i+2]
    if len(set(values)) == 1:
        assert mixed[-1] == mixed[0]
    if min(values) >= 0 and k:
        assert mixed[-1] <= central(n) * full
        if sum(v != 0 for v in values) == 1:
            assert mixed[-1] == central(n) * full
    return mixed[-1]


def test_trace():
    for n in range(0, 9, 2):
        for k in range(4):
            for vals in product((-2, 0, 1), repeat=2**max(k-1, 0)):
                column_check(k, n, vals)
        # The law with relative weight r for agreement has covariance
        # determinant 4r/(1+r)^2, approaching singularity as r grows.
        for r in (1, 3, 10**9):
            direct = comb(n, n//2) * sum(
                comb(n//2, j)**2 * r**(2*j) for j in range(n//2 + 1))
            assert column_check(2, n, (r, 1)) == direct
    for n in (2, 4):
        column_check(4, n, (-7, 13, 5, 0, 3, -1, -4, 1))
        column_check(4, n, (5, 7, 11, 3, 1, 6, 0, 23))
    # Without central symmetry the independent lower bound can fail.
    assert 2 * 3 * 1 < central(2) * (3 + 1)**2


def sign(x, i):
    return 1 - 2 * ((x >> i) & 1)


def layer(n):
    return [x for x in range(2**n) if 2 * x.bit_count() == n]


def channel(n):
    """Compute by minimum Hamming distance, with no subset test."""
    members = layer(n)
    columns = defaultdict(Q)
    flips = defaultdict(Q)
    for x in range(2**n):
        dist = min((x ^ y).bit_count() for y in members)
        assert 2 * dist == abs(n - 2 * x.bit_count())
        targets = [y for y in members if (x ^ y).bit_count() == dist]
        assert targets == [y for y in members if x & y in (x, y)]
        probability = Q(1, 2**n * len(targets))
        for y in targets:
            columns[y] += probability
            flips[x ^ y] += probability
    assert set(columns.values()) == {Q(1, len(members))}
    assert sum(flips.values()) == 1
    return flips


def logsum(values):
    values = list(values)
    top = max(values)
    return top + log(fsum(exp(x-top) for x in values))


def mean(values):
    values = list(values)
    return fsum(values) / len(values)


def gauge_test(n):
    spins = range(2**n)
    members, c = layer(n), central(n)
    law = channel(n)
    pairs = list(combinations(range(n), 2))
    rho = Q(1)
    if n:
        corr = {sum(p*sign(f, i)*sign(f, j) for f, p in law.items())
                for i, j in pairs}
        assert len(corr) == 1
        rho, = corr
        assert -1 <= rho <= 1 and n*(1-rho)**2 <= 4
        if n == 2:
            assert rho == 0
    quad = [sum((i - j*j + 3)*sign(s, i)*sign(s, j) for i, j in pairs)
            for s in spins]
    for h in [quad, [0] * len(spins), [(s**3 % 37) - 13 for s in spins]]:
        smooth = [sum(p*h[s ^ f] for f, p in law.items()) for s in spins]
        gauged = [logsum(h[y ^ t] for y in members) for t in spins]
        upper = log(c) + logsum(h)
        assert abs(logsum(gauged) - log(len(spins)) - upper) < 2e-12
        assert log(c) + logsum(smooth) <= mean(gauged) + 2e-12
        assert mean(gauged) <= upper + 2e-12
        if h == quad:
            assert smooth == [rho*x for x in quad]
            assert n * (upper - mean(gauged))**2 <= 4*max(h)**2 + 2e-12
        for a in (0.125, 1, 2.5):
            pressure = (logsum(a*x for x in gauged) - log(len(spins))) / a
            assert log(c) + logsum(smooth) <= pressure + 2e-12
            assert pressure <= logsum(h) + 2e-12
    if n == 4:
        def tilted(u, v):
            overlap = n - 2 * (u ^ v).bit_count()
            return quad[u] - 2 * quad[v] + abs(overlap)
        actual = mean(logsum(tilted(x ^ t, y ^ t) for x in members for y in members)
                      for t in spins)
        full = logsum(tilted(x, y) for x in spins for y in spins)
        loss = 6 * max(map(abs, quad)) / sqrt(n) + 2 * sqrt(n)
        assert full + 2*log(c) - loss <= actual <= full


def centering(n):
    edges = list(combinations(range(n), 2))
    for p in (Q(0), Q(1, 3), Q(1)):
        for g in product((0, 1), repeat=len(edges)):
            if p in (0, 1) and any(a != p for a in g):
                continue
            for s in layer(n):
                raw = sum(a*sign(s, i)*sign(s, j) for a, (i, j) in zip(g, edges))
                centered = sum((a-p)*sign(s, i)*sign(s, j)
                               for a, (i, j) in zip(g, edges))
                assert raw == centered - p * n / 2
                if p in (0, 1):
                    assert centered == 0


if __name__ == "__main__":
    test_trace()
    for size in range(0, 9, 2):
        gauge_test(size)
    for size in (2, 4):
        centering(size)
    print("Replica sums, nearest balanced layer, pressure and edge shifts passed.")
