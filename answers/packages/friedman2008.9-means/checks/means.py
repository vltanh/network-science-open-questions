"""Exact checks for the moment, sign, and rare defect calculations."""

from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, prod


def gamma_interval(a):
    """Enclose Gamma(a/3) from its integral on [0, 8] and a tail bound."""
    assert a in (1, 2)
    r = F(a, 3)

    def partial(k):
        return sum(F(2**a * (-8)**j, factorial(j)) / (r + j) for j in range(k + 1))

    # For x >= 8 the integrand is at most exp(-x).
    assert sum(F(8**k, factorial(k)) for k in range(10)) > 1000
    return partial(39), partial(40) + F(1, 1000)


def airy():
    a, b = gamma_interval(2)
    c, d = gamma_interval(1)
    assert F(35, 100)**3 < 1 / (9 * b**3) <= 1 / (9 * a**3) < F(36, 100)**3
    assert F(25, 100)**3 < 1 / (3 * d**3) <= 1 / (3 * c**3) < F(26, 100)**3
    A, B = F(36, 100), F(26, 100)
    assert A**3 / (2 * F(25, 100)**2) < F(38, 100)
    assert (A + B)**2 / 2 + B**2 + A * B / 3 < F(55, 100)**2
    assert A * B / 3 < F(1, 4)
    assert F(35, 100) - (A + B) / 6 > 0


def gue_trace(n, j):
    """Unscaled Gaussian trace from the Harer-Zagier generating series."""
    factor = prod(range(1, 2 * j, 2))
    return factor * sum(2**k * comb(j, k) * comb(n, k + 1)
                        for k in range(j + 1))


def powers():
    for n in (1, 2, 5, 19, 101, 997):
        s = []
        for j in range(47):
            catalan = comb(2 * j, j) // (j + 1)
            ratio = F(gue_trace(n, j), n**(j + 1) * catalan)
            assert 1 <= ratio <= (1 + F(j**2, 4 * n**2))**j
            if j >= 2:
                assert ratio == s[-1] + F(j * (j - 1), 4 * n**2) * s[-2]
            s.append(ratio)
        assert s[:2] == [1, 1]


def fixed_points():
    for n in range(2, 7):
        histogram = Counter(frozenset(i for i in range(n) if p[i] == i)
                            for p in permutations(range(n)))
        event = sum(histogram[x] * histogram[y]
                    for x, y in product(histogram, repeat=2) if x & y)
        probability = F(event, factorial(n)**2)
        expansion = sum((-1)**(j + 1) * F(factorial(n - j), factorial(j) * factorial(n))
                        for j in range(1, n + 1))
        assert F(1, n) - F(1, 2 * n * (n - 1)) <= probability == expansion <= F(1, n)


def edges(pairs):
    return tuple(sorted(tuple(sorted(e)) for e in pairs))


def surgery():
    """Open defects of a cubic pseudograph, and reconstruct the input from the image."""
    # A loop at 0 and a digon on 1 and 2 use two stubs per center.
    defects = ((0, 1), (3, 6), (4, 7))
    free = ((2, 9), (5, 12), (8, 15))
    # Auxiliary pairs have six distinct endpoints outside the centers.
    auxiliary = ((18, 27), (21, 30), (24, 33))
    spare = tuple(i for i in range(36)
                  if all(i not in e for e in defects + free + auxiliary))
    # Pair the remaining two stubs at each ordinary vertex along a cycle.
    tail = tuple((spare[2*i+1], spare[(2*i+2) % len(spare)]) for i in range(len(spare)//2))
    original = edges(defects + free + auxiliary + tail)
    assert sorted(v for e in original for v in e) == list(range(36))
    counts = Counter((a // 3, b // 3) for a, b in original)
    assert [e for e in counts if e[0] == e[1]] == [(0, 0)]
    assert {e: k for e, k in counts.items() if k > 1} == {(1, 2): 2}
    outputs = set()
    for order, flips in product(permutations(auxiliary), product((0, 1), repeat=3)):
        links = []
        for (i, j), (a, b), flip in zip(defects, order, flips):
            if flip:
                a, b = b, a
            links.extend(((i, a), (j, b)))
        result = edges(tuple(links) + free + tail)
        vertices = [(a // 3, b // 3) for a, b in result]
        assert len(set(vertices)) == len(vertices) and all(a != b for a, b in vertices)
        outputs.add(result)
        partner = {a: b for e in result for a, b in (e, e[::-1])}
        marked = {i for pair in defects for i in pair}
        unmarked = tuple(e for e in result if not (marked & set(e)))
        inverse = edges(unmarked + defects + tuple((partner[i], partner[j]) for i, j in defects))
        assert inverse == original
    assert len(outputs) == factorial(3) * 2**3


if __name__ == "__main__":
    airy()
    powers()
    print("Airy sign bounds and normalized Gaussian moment recurrence agree.")
    fixed_points()
    surgery()
    print("Common fixed points and inverse pairing operations agree.")
