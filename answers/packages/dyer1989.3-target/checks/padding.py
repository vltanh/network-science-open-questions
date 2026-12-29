"""Exact diagnostics for indexed partitions. Run with Python assertions enabled."""

from functools import cache
from itertools import combinations, combinations_with_replacement, product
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


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_tags()
    no = (26, 27, 28, 38, 40, 41)
    assert counts(no, 100) == 0
    verify_list(no, 100)
    for r in [1, 2, 3]:
        for a in combinations_with_replacement(range(6), 3 * r):
            b, remainder = divmod(sum(a), r)
            if remainder == 0 and a[-1] <= b:
                verify_list(a, b)
    print("Verified tags, midpoint identities, indexed counts, ranges and distinctness.")


if __name__ == "__main__":
    main()
