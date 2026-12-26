"""Burnside calculation for the generating functions by order at fixed excess."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, gcd

from hearts import hearts, legal, qualifies


def actions(k, pairs):
    for perm in permutations(range(k)):
        images = tuple((perm[x], perm[y]) for x, y in pairs)
        if tuple(sorted(images)) != pairs:
            continue
        for sigma in permutations(range(len(pairs))):
            if all(pairs[j] == images[i] for i, j in enumerate(sigma)):
                yield sigma


def cycles(sigma):
    unseen = set(range(len(sigma)))
    while unseen:
        cycle = []
        v = min(unseen)
        while v in unseen:
            unseen.remove(v)
            cycle.append(v)
            v = sigma[v]
        yield cycle


def terms(r, s=None, *, exact=False, complement=False):
    """Map (base order, sizes of free cycles) to a rational coefficient."""
    result = defaultdict(Fraction)
    if s is None:
        s = r
    cutoff = max(2, s + 1 + int(exact))
    for k, pairs in hearts(r):
        group = tuple(actions(k, pairs))
        for sigma in group:
            blocks = list(cycles(sigma))
            for values in product(range(1, cutoff + 1), repeat=len(blocks)):
                weights = [0] * len(pairs)
                free = []
                for block, value in zip(blocks, values, strict=True):
                    for i in block:
                        weights[i] = value
                    if value == cutoff:
                        free.append(len(block))
                links = tuple((x, y, weights[i]) for i, (x, y) in enumerate(pairs))
                if legal(links) and qualifies(k, links, s, exact=exact) != complement:
                    result[sum(weights) - r, tuple(sorted(free))] += Fraction(1, len(group))
    return result


def coefficients(series, limit):
    total = [Fraction()] * (limit + 1)
    for (base, free), factor in series.items():
        if base > limit:
            continue
        row = [0] * (limit + 1)
        row[base] = 1
        for d in free:
            for j in range(base + d, limit + 1):
                row[j] += row[j - d]
        for j, value in enumerate(row):
            total[j] += value * factor
    assert all(v.denominator == 1 for v in total)
    return list(map(int, total))


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def verify(r, numerator, denominator):
    """Verify equality after clearing the common denominator through its degree bound."""
    common_degree = (3 * r) * (3 * r + 1) // 2
    degree = common_degree + max(3 * r * (r + 1) - r + len(denominator) - 1,
                                 len(numerator) - 1)
    counts = coefficients(terms(r), degree)
    assert multiply(counts, denominator)[:degree + 1] == (
        numerator + [0] * (degree + 1 - len(numerator)))
    return counts


def factor(d):
    return [1] + [0] * (d - 1) + [-1]


def rotations(q, k):
    """Chord sets on a fixed cycle with at least one uncovered position."""
    count = Fraction()
    for t in range(1, q + 1):
        for cuts in combinations(range(1, q), t - 1):
            spaces = sum(comb(y - x - 1, 2) for x, y in zip((0,) + cuts, cuts + (q,)))
            count += Fraction((-1) ** (t + 1) * q * comb(spaces, k), t)
    assert count.denominator == 1
    return int(count)


def ceiling(m, r):
    count = 0
    for d in range(1, m + 1):
        if m % d == 0 and r % d == 0:
            phi = sum(1 for j in range(1, d + 1) if gcd(j, d) == 1)
            count += phi * rotations(m // d, r // d)
    assert count % m == 0
    return count // m


def top(series, order):
    """The limit after multiplication by (1-z)^order, using positive terms."""
    total = 0
    for (_, free), weight in series.items():
        assert len(free) <= order
        if len(free) == order:
            for d in free:
                weight /= d
            total += weight
    return total


if __name__ == "__main__":
    d1 = multiply(multiply(factor(1), factor(1)), factor(2))
    a = verify(1, [0, 0, 0, 1], d1)
    assert all(a[m] == (m - 1) ** 2 // 4 for m in range(3, len(a)))
    d2 = multiply(d1, multiply(multiply(factor(2), factor(3)), factor(4)))
    b = verify(2, [0] * 4 + [1, 2, 10, 18, 29, 23, 19, 2, -2, -2, 0, 2], d2)
    assert b[4:10] == [1, 4, 19, 57, 150, 322]
    for s, expected in enumerate((
        [16, 58, 165, 365, 733, 1317, 2242],
        [13, 46, 135, 307, 632, 1159, 2006],
        [1, 4, 19, 57, 150, 322, 640],
        [0, 0, 0, 1, 7, 27, 84],
    )):
        assert coefficients(terms(2, s), 10)[4:] == expected
    for r, all_lead, ceil_lead, marked in (
        (1, Fraction(1, 2), 1, Fraction(1, 2)),
        (2, Fraction(17, 8), Fraction(5, 2), Fraction(11, 2)),
    ):
        assert top(terms(r, 0), 3 * r) == all_lead
        ceiling_terms = terms(r, 0, exact=True)
        assert top(ceiling_terms, 2 * r) == ceil_lead
        counts = coefficients(ceiling_terms, 13)
        for m in range(2, len(counts)):
            assert counts[m] == ceiling(m, r)
        for s in (2, 3, 4):
            failed = terms(r, s, complement=True)
            assert top(failed, 2 * r + 1) == marked * comb(s + r - 3, r - 1)
    print("The generating functions, ceiling counts and leading terms agree.")
