"""Exact finite checks for small-set expansion and random lifts."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def reach(rows, subset):
    total = 0
    for i in subset:
        total |= rows[i]
    return total


def transpose(rows):
    result = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            result[j] |= 1 << i
    return result


def operations(q):
    if q in (4, 8):
        modulus = {4: 0b111, 8: 0b1011}[q]

        def mul(a, b):
            out = 0
            while b:
                if b & 1:
                    out ^= a
                b >>= 1
                a <<= 1
                if a >= q:
                    a ^= modulus
            return out

        return mul, lambda a, b: a ^ b
    assert q in (2, 3, 5, 7, 13, 17)
    return lambda a, b: a * b % q, lambda a, b: (a - b) % q


def chart(q):
    field = range(q)
    mul, sub = operations(q)
    for a in range(1, q):
        assert {mul(a, b) for b in field} == set(field)

    def pencil(pt):
        match pt:
            case ():
                return [()] + [(a,) for a in field]
            case (x,):
                return [()] + [(x, r) for r in field]
            case (a, b):
                return [(a,)] + [(a, b, c) for c in field]
            case (x, y, r):
                lines = [(x, r)]
                for a in field:
                    b = sub(mul(x, a), y)
                    c = sub(mul(x, sub(b, y)), r)
                    lines.append((a, b, c))
                return lines

    d = q + 1
    n = d * (q * q + 1)
    labels = [v for k in range(4) for v in product(field, repeat=k)]
    idx = {v: i for i, v in enumerate(labels)}
    assert len(idx) == n
    rows = [sum(1 << idx[line] for line in pencil(v)) for v in labels]
    cols = transpose(rows)
    universe = (1 << n) - 1
    for sides in (rows, cols):
        assert all(row.bit_count() == d for row in sides)
    points = [reach(rows, bits(row)) for row in cols]
    for row in rows:
        assert reach(points, bits(row)) == universe

    def grid(sides, lset, rset):
        assert len(lset) == len(rset) == d
        for t in range(1, 2 * d + 1):
            sample = lset[:t // 2] + rset[:(t + 1) // 2]
            assert len(set(sample)) == t
            assert reach(sides, map(idx.get, sample)).bit_count() == d * t - t * t // 4

    grid(rows, [()] + [(0, 0, r) for r in field], [(0,)] + [(a, 0) for a in field])
    if q % 2 == 0:
        grid(cols, [()] + [(0, s, 0) for s in field], [(0,)] + [(u, 0) for u in field])
    if q <= 3:
        for t in range(1, 7):
            lower = d * t - t * t // 4
            for sides in (rows, cols):
                actual = min(reach(sides, subset).bit_count()
                             for subset in combinations(range(n), t))
                assert actual == lower + int(sides is cols and q == 3 and t == 6)
    print(f"q={q} side={n} grid={2*d} -> {d*d}")


def union_test(q):
    d = q + 1
    n = d * (q * q + 1)
    cap = 2 * d
    a = (d + 1) // 2
    criterion = Fraction(4 * n * 3**a * (a * cap)**(d - a), n**(d - a))
    if q in (13, 17):
        assert criterion < 1
    total = Fraction(0)
    for t in range(1, cap + 1):
        y = d * t // 2
        term = comb(n, t) * comb(n, y) * Fraction(y, n)**(d * t)
        total += 2 * term
        if d % 2 == 0:
            assert term <= (criterion / 4)**t
    if q == 7:
        assert total > 1
    if q == 8:
        assert total < Fraction(1, 10_000)
    if q in (13, 17):
        assert total < Fraction(2, 3)
    print(f"q={q} doubled sum {float(total):.6g}, integer test ratio {float(criterion):.6g}")


def tiny_lifts(d, h):
    n = d * h
    count = factorial(h)**(d * d)
    subsets = [list(bits(s)) for s in range(1 << n)]
    hist = [[0] * (1 << n) for _ in subsets]
    for perms in product(permutations(range(h)), repeat=d * d):
        rows = [sum(1 << (j * h + perms[i * d + j][u]) for j in range(d))
                for i in range(d) for u in range(h)]
        assert all(row.bit_count() == d for row in rows + transpose(rows))
        for freq, subset in zip(hist, subsets):
            freq[reach(rows, subset)] += 1
    for freq, subset in zip(hist, subsets):
        assert sum(freq) == count
        t = len(subset)
        for r in range(1, d * t + 1):
            failures = sum(v for mask, v in enumerate(freq) if mask.bit_count() <= d * t - r)
            assert failures * h**r <= count * comb(d * t, r) * t**r
        for i in range(n):
            for mask in range(1 << n):
                if mask & (1 << i):
                    freq[mask] += freq[mask ^ (1 << i)]
        for hits, outputs in zip(freq, subsets):
            assert hits * n**(d * t) <= count * len(outputs)**(d * t)
    print(f"All lifts, collision levels and rectangles d={d}, h={h}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for size in (2, 3, 4, 5, 7, 8, 13, 17):
        chart(size)
    for size in (7, 8, 13, 17):
        union_test(size)
    for degree, fiber in ((1, 1), (1, 4), (2, 2), (2, 3), (3, 2)):
        tiny_lifts(degree, fiber)
