"""Exact finite checks for deterministic geodesics on subsets."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, factorial
from random import Random


def route(initial, order):
    """Emit directed arcs in the order of travel."""
    m = len(initial)
    blocks = [(i,) for i in range(m)]
    current = list(initial)
    level = 0
    while blocks:
        active = [blocks[i] for i in order[level, len(blocks)]]
        blocks = []
        for left, right in zip(active[::2], active[1::2]):
            if initial[left[0]] == initial[right[0]]:
                blocks.append(left + right)
            else:
                for x, y in zip(left, right):
                    a, b = (x, y) if current[x] else (y, x)
                    assert current[a] == 1 and current[b] == 0
                    yield tuple(current), a, b
                    current[a], current[b] = 0, 1
        level += 1
    assert all(x != y for x, y in zip(initial, current))


def stage(colors, a, b, perm):
    """Return acceptance, rejection or the contracted marked coloring."""
    a, b = perm.index(a), perm.index(b)
    if a // 2 == b // 2:
        return True
    if a % 2 != b % 2:
        return False
    row = [colors[i] for i in perm]
    if row[a ^ 1] != 1 - a % 2 or row[b ^ 1] != b % 2:
        return False
    parents = []
    for i in range(0, len(row), 2):
        if i == 2 * (a // 2):
            u = len(parents)
            parents.append(1)
        elif i == 2 * (b // 2):
            v = len(parents)
            parents.append(0)
        elif row[i] == row[i + 1]:
            parents.append(row[i])
    assert sum(parents) * 2 == len(parents)
    return tuple(parents), u, v


def accepts(arc, order):
    level = 0
    while isinstance(arc, tuple):
        arc = stage(*arc, order[level, len(arc[0])])
        level += 1
    return arc


def balanced(m):
    for ones in combinations(range(m), m // 2):
        yield tuple(int(i in ones) for i in range(m))


def schedules(m):
    rng = Random(m)
    for kind in range(3):
        order = {}
        for level in range(m.bit_length()):
            for r in range(2, m + 1, 2):
                p = list(range(r))
                if kind == 1 or (kind == 2 and level == 0):
                    rng.shuffle(p)
                order[level, r] = tuple(p)
        yield order


def check_inverse(m):
    """Compare the inverse test with every arc in every forward path."""
    for order in schedules(m):
        arcs = Counter(arc for x in balanced(m) for arc in route(x, order))
        assert sum(arcs.values()) == comb(m, m // 2) * (m // 2)
        for row in balanced(m):
            for a in range(m):
                for b in range(m):
                    if row[a] and not row[b]:
                        arc = row, a, b
                        assert arcs[arc] == int(accepts(arc, order)), arc


def check_shuffle(m):
    """Exact one-stage expectation and exchangeability of the survivor list."""
    d = m // 2
    initial = (1,) * d + (0,) * d
    histogram = Counter()
    parents = defaultdict(Counter)
    total = Fraction()
    for perm in permutations(range(m)):
        z = sum(initial[i] == initial[j] for i, j in zip(perm[::2], perm[1::2]))
        histogram[z] += 1
        outcome = stage(initial, 0, d, perm)
        if isinstance(outcome, tuple):
            size = len(outcome[0])
            total += Fraction(2, size)
            parents[size][outcome] += 1
        else:
            total += int(outcome)
    assert d * total == factorial(m)
    for r, counts in parents.items():
        assert len(counts) == comb(r, r // 2) * (r // 2)**2
        assert len(set(counts.values())) == 1
    for z in range(d + 1):
        assert histogram[z] * (d-z) * (d-z-1) == histogram[z+2] * (z+2)**2


def check_radial(n, k):
    b = n - k
    size = comb(n, k)
    layer = [comb(b, j) * comb(k, j) for j in range(k + 1)]
    assert sum(layer) == size
    assert sum(j*w for j, w in enumerate(layer)) == k * comb(n-1, k)
    assert sum(j*j*w for j, w in enumerate(layer)) == k*b * comb(n-2, k-1)
    exposure = [comb(b-1, j-1) * comb(k-1, j-1) for j in range(1, k+1)]
    assert sum(exposure) == comb(n-2, k-1)
    assert sum(Fraction(w, j) for j, w in enumerate(exposure, 1)) == Fraction(size, n)
    for j in range(k):
        flux = layer[j] * (k-j) * (b-j)
        assert flux == layer[j+1] * (j+1)**2
        crossing = sum(layer[i] * layer[r] * (r-i) for i in range(j+1)
                       for r in range(j+1, k+1))
        assert size * flux == n * crossing


def switch(row, colors):
    """A proof-only switch between equal colors in the first three slots."""
    i, j = next((i, j) for i, j in combinations(range(3), 2) if colors[i] == colors[j])
    return (row[3] == int(i == 0 and j == 2)
            and sum(row[:3]) == 1 and (row[i] or row[j]))


def check_translation(n, W, a, b, d):
    """Group good selector sets by the full data used in the inverse test."""
    columns = (1, 2, 3)
    groups = defaultdict(Counter)
    outside = set(range(n)) - W
    for left, right in product(combinations(W - {a}, d-1), combinations(outside - {b}, d-1)):
        S = sorted({a, b, *left, *right})
        mask = tuple(int(i in W) for i in S)
        seed = 0
        span = {0}
        for start in range(0, n-3, 4):
            I = range(start, start + 4)
            row = tuple(int(i in S) for i in I)
            col = columns[start // 4 % len(columns)]
            if sum(row[:3]) == 1 and (row[1] or (row[2] and row[3])):
                seed ^= col
            if a not in I and b not in I and switch(row, tuple(i in W for i in I)):
                span |= {x ^ col for x in span}
        if len(span) == 4:
            groups[mask, S.index(a), S.index(b)][seed] += 1
    assert groups
    for counts in groups.values():
        assert len(counts) == 4 and len(set(counts.values())) == 1


def inner_code(s):
    """Choose columns minimizing the exact conditional number of failures."""
    n = 64 * s
    words = range(1, 1 << s)
    weight = [0] * (1 << s)
    for remaining in reversed(range(n)):
        tails = [0]
        for i in range(n // 4):
            tails.append(tails[-1] + comb(remaining, i))

        def failures(column):
            return sum(tails[max(0, n // 4 - weight[x] - ((x & column).bit_count() % 2))]
                       for x in words)

        best = min(range(1 << s), key=failures)
        for x in words:
            weight[x] += (x & best).bit_count() % 2
    assert min(weight[1:]) >= n // 4
    return weight


def check_code():
    """Concatenation over GF(8) with binary modulus X^3 + X + 1."""
    weight = inner_code(3)

    def multiply(x, y):
        out = 0
        while y:
            if y & 1:
                out ^= x
            y >>= 1
            x = (x << 1) ^ (11 if x & 4 else 0)
        return out

    for coefficients in product(range(8), repeat=4):
        if not any(coefficients):
            continue
        total = 0
        for u in range(8):
            value = 0
            for x in coefficients:
                value = multiply(value, u) ^ x
            total += weight[value]
        assert total >= 8 * 64 * 3 // 8


if __name__ == "__main__":
    for m in range(2, 15, 2):
        check_inverse(m)
        if m <= 8:
            check_shuffle(m)
    for n in range(2, 49):
        for k in range(1, n // 2 + 1):
            check_radial(n, k)
    check_translation(16, set(range(6)), 1, 7, 4)
    check_translation(19, set(range(0, 16, 2)), 0, 17, 5)
    check_translation(23, {0, 1, 2}, 0, 4, 3)
    check_code()
    print("Verified inverse tests, survivor distributions, radial cuts and seed averaging.")
