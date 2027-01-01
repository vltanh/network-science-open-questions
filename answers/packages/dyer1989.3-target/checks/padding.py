"""Exact diagnostics for indexed partitions. Run with Python assertions enabled."""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial


def counts(values, goal):
    """Count partitions, choosing the block of the least unused index."""
    blocks = [[] for _ in values]
    for i, j, k in combinations(range(len(values)), 3):
        if values[i] + values[j] + values[k] == goal:
            blocks[i].append((1 << j) + (1 << k))

    @cache
    def visit(unused):
        if unused == 0:
            return 1
        low = unused & -unused
        rest = unused ^ low
        return sum(visit(rest ^ pair) for pair in blocks[low.bit_length() - 1]
                   if pair & rest == pair)

    return visit((1 << len(values)) - 1)


def pad(a, b, center, z):
    out = [center + 7 * (3 * x - b) for x in a]
    for i in z:
        out.extend([center + 7 * i + 1, center + 7 * i + 2, center - 14 * i - 3])
    assert len(out) == len(a) + 3 * len(z)
    assert sum(out) == center * len(out)
    return out


def verify_tags():
    def zero_sums(tags, modulus):
        return {v for v in combinations_with_replacement(tags, 3)
                if sum(v) % modulus == 0}

    assert zero_sums([0, 1, 2, -3], 7) == {(0, 0, 0), (1, 2, -3)}
    assert zero_sums([1, 2, -3], 8) == {(1, 2, -3)}
    for i, j, k in product(range(-10, 11), repeat=3):
        if i + j == 2 * k:
            charge = i * i + j * j - 2 * k * k
            assert 2 * charge == (i - j) ** 2
            assert (charge == 0) == (i == j == k)


def verify_list(a, b):
    r = len(a) // 3
    want = counts(a, b)
    for p in range(5):
        z = [i - p // 2 for i in range(p)]
        out = pad(a, b, 11, z)
        assert counts(out, 33) == want
        t = 28 * (r + 4 * b)
        out = pad([x + b for x in a], 4 * b, t, [0] * p)
        assert all(3 * t < 4 * x and 2 * x < 3 * t for x in out)
        assert counts(out, 3 * t) == want * factorial(p) ** 2

    for p in [2 * b, 2 * b + 1, 2 * b + 84]:
        m = r + p
        out = pad(a, b, 28 * m, [i - p // 2 for i in range(p)])
        assert all(21 * m < x < 42 * m for x in out)
        assert len(set(out)) == len(set(a)) + 3 * p
        if m >= 84:
            assert 84 * m <= m * m


def valid(values, m, target):
    return (len(set(values)) == len(values) == 3 * m
            and sum(values) == m * target
            and all(target < 4 * x and 2 * x < target for x in values))


def adjusted(target):
    return target + 3 * (target % 4)


def thresholds(bound):
    """Least allowed target in each residue class modulo four."""
    for residue in range(4):
        target = 4 * ((bound + 3) // 4 - residue) + residue
        assert target % 4 == residue
        assert adjusted(target - 4) < bound <= adjusted(target)
        yield target


def middle(p, target, margin, forced):
    low = target // 4 + margin
    rows = []
    for i in range(1, p + 1):
        if forced:
            x, y = low + 2 * i - 1, low + 2 * i
        else:
            j = (p + 1 if 2 * i <= p else 2 * p + 2 - p % 2) - 2 * i
            x, y = low + i, low + p + j
        z = target - x - y
        assert low < x < y <= low + 2 * p < z < target - 2 * (target // 4) - margin
        rows.extend((x, y, z))
    assert valid(rows, p, target)
    return rows


def verify_targets():
    for m in range(1, 129):
        bound = 18 * m + 6
        least = 18 * m - (1 if m % 2 == 0 else 3)
        assert min(thresholds(bound)) == least
        for target in thresholds(bound):
            middle(m, target, 0, False)
        if m % 2:
            witness = middle(m, 18 * m, 0, False)
            assert sorted(witness) == list(range(18 * m // 4 + 1, 18 * m // 4 + 1 + 3 * m))
    for m in range(1, 5):
        for target in range(1, 18 * m + 8):
            allowed = range(target // 4 + 1, (target + 1) // 2)
            exists = any(sum(values) == m * target for values in combinations(allowed, 3 * m))
            assert exists == (adjusted(target) >= 18 * m + 6)
            if exists:
                assert counts(middle(m, target, 0, False), target) > 0


def shell(x, y, z, target, margin, filler):
    low = target // 4
    a = [low + 8 * i + 1 for i in x]
    b = [low + 8 * i + 2 for i in y]
    c = [target - 2 * low - (8 * i + 3) for i in z]
    assert max(a + b) < low + margin < min(filler)
    assert max(filler) < target - 2 * low - margin < min(c)
    values = a + b + c + filler
    assert valid(values, len(x) + len(filler) // 3, target)
    pool = set(values)
    for i, high in enumerate(c):
        pairs = {(v, target - high - v) for v in pool
                 if v < target - high - v and target - high - v in pool}
        expected = {tuple(sorted((a[j], b[k]))) for j in range(len(a)) for k in range(len(b))
                    if x[j] + y[k] == z[i]}
        assert pairs == expected
    return values


def verify_source(a, b, c, t):
    r, margin = len(a), 8 * t
    assert len(b) == len(c) == r > 0
    assert len(set(a + b + c)) == 3 * r and sum(a + b + c) == r * t
    assert 0 < min(a + b + c) <= max(a + b + c) < t
    z = [t - i for i in c]
    expected = sum(all(x + y == goal for x, y, goal in zip(aa, bb, z))
                   for aa in permutations(a) for bb in permutations(b))
    for p in range(1, 7):
        for forced in (False, True):
            bound = (24 * p if forced else 18 * p + 6) + 12 * margin
            for target in thresholds(bound):
                filler = middle(p, target, margin, forced)
                query = shell(a, b, z, target, margin, filler)
                divisor = counts(filler, target)
                assert divisor > 0 and counts(query, target) == expected * divisor
                if forced:
                    assert divisor == 1
                else:
                    normal = shell(range(r), range(r), range(0, 2 * r, 2),
                                   target, margin, filler)
                    assert counts(normal, target) == divisor
    return expected


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_tags()
    verify_targets()
    cases = [
        ((1,), (2,), (3,), 6),
        ((1, 2), (3, 4), (5, 9), 12),
        ((1, 2), (3, 4), (5, 7), 11),
        ((1, 2, 3), (4, 5, 6), (7, 8, 9), 15),
        ((1, 2, 3, 4), (5, 6, 7, 8), (9, 10, 11, 14), 20),
    ]
    assert {0, 1, 2} <= {verify_source(*data) for data in cases}
    assert counts(tuple(range(14, 23)), 54) >= 2
    no = (26, 27, 28, 38, 40, 41)
    assert counts(no, 100) == 0
    verify_list(no, 100)
    for r in [1, 2, 3]:
        for a in combinations_with_replacement(range(6), 3 * r):
            b, remainder = divmod(sum(a), r)
            if remainder == 0 and a[-1] <= b:
                verify_list(a, b)
    print("Verified target feasibility, pairings, exact counts, strict ranges and padding.")


if __name__ == "__main__":
    main()
