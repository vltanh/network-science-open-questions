"""Exact finite tests for the trace-order criteria. Run with Python 3.11 or later."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import isqrt, prod


def direct(d, depth):
    """Build quotient walks by exposing partial bijections in order of first visit."""
    cyclic, total = ([0] * (depth + 1) for _ in range(2))
    known = {}
    counts = [0] * d

    def visit(k, v, rank, x, last, used, weight):
        if k and x == 0:
            assert rank in (1, 2)
            term = 1 if rank == 2 else (sum(a * a for a in counts) - v * v) // 2
            total[k] += weight * term
            # The first letter has canonical name 0, whose inverse is 1.
            if last != 1:
                cyclic[k] += weight * term
        if k == depth:
            return
        for a in range(2 * used + int(used < d)):
            if a ^ 1 == last:
                continue
            if (a, x) in known:
                visit(k + 1, v, rank, known[a, x], a, used, weight)
                continue
            # Choose the name and sign of a generator at its first appearance.
            new = a == 2 * used
            mult = 2 * (d - used) if new else 1
            for y in range(v if rank == 2 else 0, v + 1):
                if (a ^ 1, y) in known:
                    continue
                known[a, x] = y
                known[a ^ 1, y] = x
                counts[a // 2] += 1
                visit(k + 1, v + (y == v), rank + (y < v), y, a,
                      used + new, weight * mult)
                counts[a // 2] -= 1
                del known[a ^ 1, y], known[a, x]

    visit(0, 1, 0, 0, -1, 0, 1)
    return cyclic, total


def uniform_entry(d, steps):
    """Off-generator entries of the letter adjacency power (J minus inversion)."""
    return ((2 * d - 1) ** steps - (-1) ** steps) // (2 * d)


def cycle_term(d, depth):
    """Sum the first Taylor correction of the rank-one cycles."""
    b = [uniform_entry(d, j) for j in range(depth + 1)]
    out = [0] * (depth + 1)
    for h in range(1, depth + 1):
        # Choose two distinct positions with different underlying generators.
        correction = -h * d * (2 * d - 2) * sum(b[j] * b[h - j] for j in range(1, h))
        for k in range(h, depth + 1, h):
            out[k] += correction
    return out


def endpoint_types(d, tails):
    """Classify outgoing letter assignments by equality, inversion, or neither."""
    vertices = sorted(set(tails))
    incidence = [[i for i, v in enumerate(tails) if v == u] for u in vertices]
    choices = [permutations(range(2 * d), len(row)) for row in incidence]
    letters = [None] * len(tails)
    patterns = Counter()
    for rows in product(*choices):
        for ends, row in zip(incidence, rows):
            for i, a in zip(ends, row):
                letters[i] = a
        types = tuple(min(2, a ^ b) for a, b in zip(letters[::2], letters[1::2]))
        patterns[types] += 1
    return patterns


def assignments(d, depth, tails):
    """Number of folded labelings as a function of chain lengths."""
    patterns = endpoint_types(d, tails)
    table = [None]
    for h in range(1, depth + 1):
        a = h - 1
        b = uniform_entry(d, a)
        table.append([b + (-1) ** a * (kind == h % 2) for kind in range(3)])
    cache = {}

    def value(lengths):
        if lengths not in cache:
            cache[lengths] = sum(
                count * prod(table[h][t] for h, t in zip(lengths, pattern))
                for pattern, count in patterns.items()
            )
        return cache[lengths]

    return value


def circuits(tails, depth):
    """Count closed cyclically nonbacktracking skeleton tours by edge multiplicity."""
    darts = range(len(tails))
    edges = range(len(tails) // 2)
    successors = [[a for a in darts if a != (b ^ 1) and tails[a] == tails[b ^ 1]]
                  for b in darts]
    walks = {(a, a, tuple(int(i == a // 2) for i in edges)): 1 for a in darts}
    for m in range(1, depth + 1):
        closed, extended = Counter(), Counter()
        for (first, last, uses), count in walks.items():
            if first in successors[last] and min(uses):
                closed[uses] += count
            if m < depth:
                for a in successors[last]:
                    nxt = list(uses)
                    nxt[a // 2] += 1
                    extended[first, a, tuple(nxt)] += count
        yield from closed.items()
        walks = extended


def subdivisions(uses, extra):
    """Choose positive chain lengths for a given number of extra steps."""
    if not uses:
        yield (), extra
        return
    u, *rest = uses
    for n in range(extra // u + 1):
        for tail, spare in subdivisions(rest, extra - n * u):
            yield (n + 1,) + tail, spare


def first_coefficients(degrees, depth):
    cyclic = {d: cycle_term(d, depth) for d in degrees}
    # Pair consecutive dart names. List the initial vertex for each dart.
    shapes = [((0, 0, 0, 0), 8), ((0, 1, 0, 1, 0, 1), 12),
              ((0, 0, 0, 1, 1, 1), 8)]
    for tails, symmetry in shapes:
        labels = {d: assignments(d, depth, tails) for d in degrees}
        sums = {d: [0] * (depth + 1) for d in degrees}
        for uses, tours in circuits(tails, depth):
            m = sum(uses)
            for lengths, extra in subdivisions(uses, depth - m):
                k = depth - extra
                # Count starts at any position, including chain interiors.
                starts, rem = divmod(tours * k, m)
                assert rem == 0
                for d in degrees:
                    sums[d][k] += starts * labels[d](lengths)
        for d in degrees:
            for k, value in enumerate(sums[d]):
                quotient, rem = divmod(value, symmetry)
                assert rem == 0
                cyclic[d][k] += quotient
    return cyclic


def add_tails(d, cyclic):
    q = 2 * d - 1
    full = cyclic.copy()
    for k in range(1, len(full)):
        for j in range(1, (k - 1) // 2 + 1):
            full[k] += (q - 1) * q ** (j - 1) * cyclic[k - 2 * j]
    return full


def check_bouquet(depth):
    """One unit loop, one loop consisting of two edges."""
    p = [3, 1, 3]
    for k in range(3, depth + 1):
        p.append(p[-1] + p[-2] + 3 * p[-3])
    tails = (0, 0, 0, 1, 1, 0)
    darts = range(6)
    power = [[int(i == j) for j in darts] for i in darts]
    for k in range(1, depth + 1):
        power = [[sum(row[i] for i in darts if i != j ^ 1 and tails[i ^ 1] == tails[j])
                  for j in darts] for row in power]
        assert sum(power[j][j] for j in darts) == p[k] + 2 + (-1) ** k
    a, b = Fraction(21, 10), Fraction(11, 5)

    def polynomial(t):
        return t ** 3 - t ** 2 - t - 3

    assert polynomial(a) < 0 < polynomial(b)
    assert 3 ** 4 < a ** 6 and b ** 4 < 3 ** 3
    for _ in range(48):
        mid = (a + b) / 2
        if polynomial(mid) > 0:
            b = mid
        else:
            a = mid
    return float(a)


def check_thresholds():
    table = {2: (2, 1), 3: (2, 1), 4: (3, 1), 5: (3, 2), 6: (4, 2),
             10: (7, 2), 20: (14, 3), 100: (49, 7)}
    for d in range(2, 201):
        q = 2 * d - 1
        first = 1 if d == 2 else next(i for i in range(1, d - 1) if (2 * i + 1) ** 2 > q)
        assert first == (isqrt(q) + 1) // 2
        if d > 2:
            def fits(r):
                return all((2 * i + 1) ** (2 * r) <= q ** (r + i) for i in range(1, d - 1))

            assert fits(isqrt(q) // 2 + 1)
            assert (q - 2) ** (2 * d) > q ** (2 * d - 2)
            lo, hi = 1, d
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if fits(mid):
                    lo = mid
                else:
                    hi = mid
            largest = lo
        else:
            largest = 2
        if d in table:
            assert (largest, first) == table[d]
            print(f"d={d:3}  largest aggregate order={largest:2}  first failing index={first}")


def main():
    check_thresholds()
    depth = 128
    lam = check_bouquet(depth)
    tests = {2: 8, 3: 7, 4: 6}
    for d, cyclic in first_coefficients(tests, depth).items():
        limit = tests[d]
        full = add_tails(d, cyclic)
        assert direct(d, limit) == (cyclic[:limit + 1], full[:limit + 1])
        print(f"d={d}  cyclic and full first coefficients agree through k={limit}")
        rate = lam if d == 2 else 3
        target = 2 * (lam ** 2 - 1) / (lam ** 2 - 3) if d == 2 else {3: 6, 4: 24}[d]
        print(f"  k    ratio    target {target:.6f}")
        for k in [32, 64, 80, 96, 112, depth]:
            leading = 4 * 3 ** (k - 1) if d == 2 else 0
            ratio = (full[k] - leading) / rate ** k
            print(f"{k:3}  {ratio:12.6f}")


if __name__ == "__main__":
    main()
