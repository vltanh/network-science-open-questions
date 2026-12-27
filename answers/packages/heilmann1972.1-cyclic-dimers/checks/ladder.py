"""Exact activity, transfer and exchange checks for the triangular ladder."""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod


def tip(i, s):
    return 2 * i - 1 + s if i else 0


def edge(u, v):
    assert u != v
    return (1 << u) | (1 << v)


def rail(i, s):
    return edge(tip(i - 1, s), tip(i, s))


def rung(i):
    return edge(tip(i, 0), tip(i, 1))


def stages(h, base=None):
    for i in range(1, h + 1):
        r = (base or 2) ** (h - i + 1)
        yield rung(i), r
        for s in (0, 1):
            yield rail(i, s), r if base else 2 * r


def masses(n, b):
    adj = [[] for _ in range(n)]
    for e in b:
        for v in range(n):
            if e & (1 << v):
                adj[v].append(e)
    assert max(map(len, adj)) <= 3

    @cache
    def z(mask):
        if not mask:
            return 1
        low = mask & (-mask)
        miss = z(mask ^ low)
        return miss + sum(
            b[e] * z(mask ^ e)
            for e in adj[low.bit_length() - 1]
            if e & mask == e
        )

    full = (1 << n) - 1
    return z(full), {e: w * z(full ^ e) for e, w in b.items()}


def ed(n, den, nums, scale):
    # Evaluate every inequality after clearing its positive denominator.
    for v in range(n):
        degree = sum(w for e, w in nums.items() if e & (1 << v))
        assert scale * degree <= (scale - 1) * den
    for mask in range(1, 1 << n):
        size = mask.bit_count()
        if size % 2:
            weight = sum(w for e, w in nums.items() if e & mask == e)
            assert 2 * scale * weight <= (scale - 1) * den * (size - 1)


def transfer(h):
    # Exact unnormalized prefix partition functions.
    z, last, u, r_old = 1, 0, 1, 0
    q = 1
    for i in range(1, h + 1):
        r = 2 ** (h - i + 1)
        q *= 2 * r
        z, last, u = (1 + r) * z + 4 * r * u + 4 * r * r * last, z, z + 2 * r * u
        assert z * r <= (2 * i + 1) * (r + 4) * q
        assert u * r * r <= (r * r + (2 * i + 1) * (r + 2)) * q
        if i > 1:
            assert r_old == 2 * r
        r_old = r
    assert z <= 3 * (2 * h + 1) * q
    return z


def directions(h):
    for i in range(1, h + 1):
        for s in (0, 1):
            yield i, s, (rail(i, s),), (rung(i),), i
        if i < h:
            yield i, 0, (rail(i + 1, 0), rail(i + 1, 1)), (rung(i), rung(i + 1)), i + 1
        else:
            yield i, 0, (rung(i),), (), i


def suffixes(i, h):
    if i > h:
        yield ()
        return
    for tail in suffixes(i + 1, h):
        yield (rung(i),) + tail
    if i < h:
        for tail in suffixes(i + 2, h):
            yield (rail(i + 1, 0), rail(i + 1, 1)) + tail


def check_exchanges(h, b, z):
    counts = Counter()
    coords = Counter()
    for i, s, high, low, j in directions(h):
        prefix = tuple(rail(k, s ^ ((i - k) % 2)) for k in range(1, i))
        coords.update(high + low)
        mass = 0
        for tail in suffixes(j + 1, h):
            for choice in (high, low):
                m = prefix + choice + tail
                assert sum(m).bit_count() == 2 * len(m)
                counts[frozenset(m)] += 1
                mass += prod(b[e] for e in m)
            assert prod(b[e] for e in high) == 2 * prod(b[e] for e in low)
        assert 24 * (2 * h + 1) * mass >= z
    assert max(counts.values()) <= 6 and max(coords.values()) <= 4


def rounded(h, z, x):
    # Convert edge coordinates to the basis (d_i^s, f_i, g).
    n = 2 * h + 1
    den = 12000 * n
    u = Counter()
    for i in range(1, h + 1):
        for s in (0, 1):
            w = x[rail(i, s)]
            u[('d', i, s)] += w
            u[('r', i)] += w
        u[('r', i)] += x[rung(i)]
    for i in range(1, h):
        w = u[('r', i)]
        u[('r', i + 1)] += w
        u[('f', i)] = -w
        for s in (0, 1):
            u[('d', i + 1, s)] += w
    copy = Counter()
    exact = Counter()
    for i, s, high, low, _ in directions(h):
        key = ('f', i) if len(high) == 2 else (('d', i, s) if low else ('r', h))
        coef = u[key]
        rounded_coef = round(Fraction(den * coef, z))
        for sign, edges in ((1, high), (-1, low)):
            for e in edges:
                copy[e] += sign * rounded_coef
                exact[e] += sign * coef
    assert exact == x
    for e in x:
        assert copy[e] > 0
        assert abs(copy[e] * z - den * x[e]) <= 2 * z
    ed(n, den, copy, 48 * n)


def verify():
    for h in range(1, 8):
        n = 2 * h + 1
        for a in (16 * h, 17 * h + 1):
            b = dict(stages(h, a))
            z, x = masses(n, b)
            assert z <= 2 * n * a ** (h * (h + 1) // 2)
            ed(n, z, x, 2 * a * n)
        b = dict(stages(h))
        z, x = masses(n, b)
        assert transfer(h) == z
        assert min(x.values()) * 24 * n >= z
        ed(n, z, x, 24 * n)
        check_exchanges(h, b, z)
        rounded(h, z, x)
    for h in (10, 20, 50, 100):
        transfer(h)
    print("Triangular ladder inequalities and basis exchanges verified.")


if __name__ == "__main__":
    verify()
