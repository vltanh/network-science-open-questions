"""Exact checks for simultaneous complex components, using the excess chain."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial, prod

ALPHA = F(5, 36)


def rate(x):
    return x * (x + 1)


def ordinary(x):
    """Nonbirth transitions before division by their total rate."""
    for i, a in enumerate(x):
        rest = x[:i] + x[i + 1:]
        yield tuple(sorted(rest + (a + 1,))), rate(a)
        for j in range(i):
            y = rest[:j] + rest[j + 1:] + (a + x[j] + 1,)
            yield tuple(sorted(y)), 2 * a * x[j]


def no_birth(x, steps):
    weights = {x: 1}
    for _ in range(steps):
        new = defaultdict(int)
        for state, w in weights.items():
            for y, factor in ordinary(state):
                new[y] += w * factor
        weights = new
    total = prod(rate(sum(x) + i) for i in range(steps))
    assert sum(weights.values()) == total
    return {y: F(w, total) for y, w in weights.items()}


def partitions(n):
    """Set partitions of range(n), with blocks in order of first occurrence."""
    if not n:
        yield ()
        return
    for pi in partitions(n - 1):
        yield pi + ((n - 1,),)
        for i, b in enumerate(pi):
            yield pi[:i] + (b + (n - 1,),) + pi[i + 1:]


def pieces(n, k):
    if k == 1:
        yield (n,)
        return
    for j in range(n + 1):
        for tail in pieces(n - j, k - 1):
            yield (j,) + tail


def block(a, t):
    return prod(rate(a + j) for j in range(t)) // factorial(t)


def formula(x, steps):
    """Distribute increments over fine colors, then invert by coarsenings."""
    weights = defaultdict(int)
    for sigma in partitions(len(x)):
        sizes = [sum(x[i] for i in d) for d in sigma]
        for ns in pieces(steps, len(sigma)):
            w = prod(block(a, u) for a, u in zip(sizes, ns))
            for pi in partitions(len(sigma)):
                mu = prod((-1)**(len(b)-1) * factorial(len(b)-1) for b in pi)
                y = tuple(sorted(sum(sizes[i] + ns[i] for i in b) for b in pi))
                weights[y] += w * mu
    return {y: F(w, block(sum(x), steps)) for y, w in weights.items() if w}


def pair_survival(r, t):
    return F(sum(comb(t, i) * prod(rate(r + j) for j in range(i))
                 * prod(rate(1 + j) for j in range(t - i)) for i in range(t + 1)),
             prod(rate(r + 1 + j) for j in range(t)))


def identity(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in a]


def determinant(a):
    rows = [row[:] for row in a]
    result = F(1)
    for j, row in enumerate(rows):
        if not row[j]:
            k = next((k for k in range(j + 1, len(rows)) if rows[k][j]), None)
            if k is None:
                return F(0)
            rows[k], rows[j] = row, rows[k]
            row, result = rows[j], -result
        result *= row[j]
        for target in rows[j + 1:]:
            ratio = target[j] / row[j]
            for k in range(j, len(row)):
                target[k] -= ratio * row[k]
    return result


def finite(width, n, target, states):
    keys = sorted((x for x in states if len(x) < width), key=lambda x: (sum(x), x))
    v = [ALPHA / rate(sum(x)) if len(x) == 1 else F(0) for x in keys]
    kernel = []
    for x in keys:
        laws = {s: formula((1,) + x, s - sum(x) - 1)
                for s in range(sum(x) + 1, n + 1)}
        kernel.append([ALPHA / rate(sum(y)) * laws.get(sum(y), {}).get(y, 0)
                       for y in keys])
    r = len(keys)
    assert all(kernel[i][j] == 0 for i in range(r) for j in range(i + 1))
    quiet = prod(rate(j) / (rate(j) + ALPHA) for j in range(1, n + 1))
    eye = identity(r)
    kpower = eye
    row = [F(0)] * r
    for d in range(1, 2 * width):
        row = [a + b for a, b in zip(row, multiply([v], kpower)[0])]
        kpower = multiply(kpower, kernel)
        matrix = [[eye[i][j] - kpower[i][j] + row[j] for j in range(r)] for i in range(r)]
        assert quiet * determinant(matrix) == target
        if d == 1 and r <= 9:
            for k in range(1, r + 1):
                for ids in combinations(range(r), k):
                    minor = [[matrix[i][j] - eye[i][j] for j in ids] for i in ids]
                    assert determinant(minor) == v[ids[0]] * prod(
                        kernel[i][j] for i, j in zip(ids, ids[1:]))


def survive(width, cutoff, test=False):
    """Integer histories. A common factor of 36 clears the rates at each step."""
    weights, den, states = {(1,): 1}, 1, set()
    for r in range(1, cutoff):
        if test:
            states.update(weights)
        new = defaultdict(int)
        lost = 0
        for x, w in weights.items():
            if len(x) < width:
                new[(1,) + x] += 5 * w
            else:
                lost += 5 * w
            for y, factor in ordinary(x):
                new[y] += 36 * factor * w
        factor = 36 * rate(r) + 5
        assert sum(new.values()) + lost == factor * sum(weights.values())
        weights, den = new, den * factor
        if r >= width:
            assert (lost * factorial(width) * 6**width
                    * prod(range(r-width+1, r+2)) <= 3**(width-1) * den)
    survival = F(sum(weights.values()), den)
    if test:
        finite(width, cutoff - 1, survival, states)
    return survival


def enclosure(width, cutoff, places):
    upper = survive(width, cutoff)
    bound = F(3**(width-1), width * factorial(width) * 6**width
              * prod(range(cutoff-width+1, cutoff+1)))
    lower = upper - bound
    unit = 10**places
    a, b = int(lower * unit), -((-upper * unit) // 1)
    assert 0 < a < b < unit and a <= lower * unit <= upper * unit <= b
    return f"0.{a:0{places}d}", f"0.{b:0{places}d}"


def main():
    for x in [(2,), (1, 1), (1, 4), (1, 1, 2), (2, 2, 3), (1, 1, 1, 1), (1, 2, 2, 3)]:
        for t in range(5):
            law = no_birth(x, t)
            assert formula(x, t) == law
            if len(x) == 2 and x[0] == 1:
                assert law.get((sum(x)+t,), 0) == 1 - pair_survival(x[1], t)
    for width in (1, 2, 3, 4):
        for n in (1, 4, 6):
            survive(width, n + 1, test=True)
        assert survive(width, width) == 1
        born = prod(ALPHA / (rate(i) + ALPHA) for i in range(1, width + 1))
        assert survive(width, width + 1) == 1 - born
    print("Block inversion, birth determinants and first failure checks passed.")
    for width, r, places in [(2, 720, 9), (3, 120, 10), (4, 70, 12)]:
        lo, hi = enclosure(width, r, places)
        print(f"Width {width}, excess {r}, interval [{lo}, {hi}]")


if __name__ == "__main__":
    main()
