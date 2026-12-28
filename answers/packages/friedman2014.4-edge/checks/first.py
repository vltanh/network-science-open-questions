"""Exact first inverse-sheet coefficients in the whole-loop and half-loop bouquets."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import comb, prod


# Each edge carries its endpoints. None denotes a fixed half-edge.
SHAPES = {
    "eight": (((0, 0), (0, 0)), 8),
    "theta": (((0, 1), (0, 1), (0, 1)), 12),
    "bar": (((0, 0), (0, 1), (1, 1)), 8),
    "tip": (((0, 0), (0, None)), 2),
}


@cache
def tours(shape, maximum):
    """Count based turns by unoriented edge multiplicities, including cyclic closure."""
    edges = SHAPES[shape][0]
    darts = []
    for i, (a, b) in enumerate(edges):
        j = len(darts)
        if b is None:
            darts.append((a, a, j, i))
        else:
            darts.extend(((a, b, j+1, i), (b, a, j, i)))
    nxt = [[v for v, g in enumerate(darts) if g[0] == h[1] and v != h[2]]
           for h in darts]
    total = Counter()
    for start, dart in enumerate(darts):
        weights = tuple(int(i == dart[3]) for i in range(len(edges)))
        layer = {(start, weights): 1}
        for _ in range(maximum):
            new = Counter()
            for (x, row), count in layer.items():
                if start in nxt[x] and all(row):
                    total[row] += count
                for y in nxt[x]:
                    i = darts[y][3]
                    new[y, row[:i]+(row[i]+1,)+row[i+1:]] += count
            layer = new
    return total


def falling(x, r):
    return prod(x-j for j in range(r))


def power_constant(d, k):
    """Constant part of (J-P)^k, for the dart reversal matrix P."""
    return ((d-1)**k - (-1)**k)//d


def trace(d, fixed, k):
    return d*power_constant(d, k) + (d if fixed or k % 2 == 0 else 0)*(-1)**k


@cache
def labelings(shape, d, fixed, lengths):
    """Count endpoint injections using the two terms of each transfer matrix."""
    q = d-1
    a = tuple(power_constant(d, l-1) for l in lengths)
    if shape == "bar":
        left, right = (q*(d-2)*a[j] + (d-2)*(not fixed)*(lengths[j] % 2)
                       for j in (0, 2))
        return left * right * d * q**(lengths[1]-1)
    if shape == "tip":
        assert fixed
        return falling(d, 3) * a[0] * q**((lengths[1]-1)//2)
    ans = 0
    for flags in product((False, True), repeat=len(lengths)):
        active = [l for l, flag in zip(lengths, flags, strict=True) if flag]
        t = len(active)
        if shape == "eight":
            if t and (fixed or not all(l % 2 for l in active)):
                continue
            choices = prod(d-2*j for j in range(t))*falling(d-2*t, 4-2*t)
        else:
            assert shape == "theta"
            mixed = not fixed and len({l % 2 for l in active}) == 2
            core = d*falling(d-2, t-1) if mixed else falling(d, t)
            choices = core * falling(d-t, 3-t)**2
        ans += choices * prod((-1)**(l-1) if flag else a[i]
                              for i, (l, flag) in enumerate(zip(lengths, flags, strict=True)))
    return ans


def brute_labels(shape, d, fixed, lengths):
    """Sum directly over injections at the branches."""
    def opposite(x):
        return x if fixed else x ^ 1

    def path(l, x, y):
        target = opposite(y) if l % 2 else y
        return power_constant(d, l-1) + (-1)**(l-1)*int(x == target)

    if shape == "eight":
        return sum(path(lengths[0], a, b) * path(lengths[1], c, e)
                   for a, b, c, e in permutations(range(d), 4))
    if shape == "tip":
        return sum(path(lengths[0], a, b) * (d-1)**((lengths[1]-1)//2)
                   for a, b, c in permutations(range(d), 3))
    choices = list(permutations(range(d), 3))
    if shape == "bar":
        return sum(path(lengths[0], a, b)*path(lengths[1], c, e)*path(lengths[2], f, g)
                   for a, b, c in choices for e, f, g in choices)
    return sum(prod(path(l, a, b) for l, a, b in zip(lengths, u, v, strict=True))
               for u in choices for v in choices)


def cycle_correction(d, fixed, parity, l):
    """The first falling factorial correction summed over cyclic words of length l."""
    choices = 1 if fixed else 2
    equal = 0
    for j in range(1, l):
        for b in range(choices):
            factors = [power_constant(d, k) + (-1)**k * int(b == (0 if fixed else k % 2))
                       for k in (j, l-j)]
            equal += d*l*prod(factors)
    count = trace(d, fixed, l)
    bonus = l*(1-parity)*count if fixed else 0
    return Q((2 if fixed else 1)*equal - l*(l-1)*count, 2) + bonus


def lengths_under(row, maximum, tip, prefix=(), used=0):
    if len(prefix) == len(row):
        yield prefix, used
    else:
        i = len(prefix)
        step = 2 if tip and i == len(row)-1 else 1
        last = (maximum-used-sum(row[i+1:])) // row[i]
        for l in range(1, last+1, step):
            yield from lengths_under(row, maximum, tip, prefix+(l,), used+l*row[i])


def first(d, fixed, parity, maximum):
    """All contributions of orders zero and one to [n^-1] E Tr H^k."""
    ans = [Q(0)]*(maximum+1)
    for l in range(1, maximum+1):
        correction = cycle_correction(d, fixed, parity, l)
        for k in range(l, maximum+1, l):
            ans[k] += correction
        if fixed and parity:
            # Path with two distinct fixed tips and l-1 ordinary edges.
            for k in range(2*l, maximum+1, 2*l):
                ans[k] += l * d * (d-1) * power_constant(d, l)
    for shape, (_, aut) in SHAPES.items():
        if shape == "tip" and not (fixed and parity):
            continue
        for row, num in tours(shape, maximum).items():
            denominator = sum(row)*aut
            for lengths, k in lengths_under(row, maximum, shape == "tip"):
                ans[k] += Q(num*k*labelings(shape, d, fixed, lengths), denominator)
    return ans


def difference(values, order):
    for _ in range(order):
        values = [b-a for a, b in zip(values, values[1:])]
    return values[-1]


def check_limits(d, fixed, parity, maximum):
    row = first(d, fixed, parity, maximum)
    q = d-1
    scale = Q((d-2)**2, q*d)
    h = d if fixed else 0
    series = sum(Q(trace(d, fixed, 2*n+1), q**n*(q**(2*n+1)-1)) for n in range(25))
    assert d*(Q(q, q-1))**2/q**25 < Q(1, 10**20)
    odd = series + (parity-1)*Q(h*q, q-1)
    for bit, degree, target in [(0, 3, 7), (1, 2, 4*odd)]:
        vals = [row[2*m+bit]/(q**m*scale) for m in range(1, (maximum-bit)//2+1)]
        # Annihilate a possible q^k term while preserving the polynomial leading coefficient.
        vals = [(q*x-y)/(q-1) for x, y in zip(vals, vals[1:])]
        observed = difference(vals, degree)
        print(d, "half" if fixed else "whole", parity, bit,
              float(observed), float(target), "error", float(abs(observed-target)))
        assert abs(observed-target) < Q(1, 1000)


def main():
    for fixed in (True, False):
        for shape, (edges, _) in SHAPES.items():
            if shape == "tip" and not fixed:
                continue
            for lengths in product(range(1, 4), repeat=len(edges)):
                if shape == "tip" and not lengths[1] % 2:
                    continue
                assert labelings(shape, 4, fixed, lengths) == brute_labels(shape, 4, fixed, lengths)
    assert tours("theta", 6)[2, 2, 2] == 48
    assert tours("bar", 6)[2, 2, 2] == 24
    assert tours("tip", 3)[2, 1] == 6
    for fixed, parity in ((False, 0), (True, 0), (True, 1)):
        check_limits(102, fixed, parity, 34)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
