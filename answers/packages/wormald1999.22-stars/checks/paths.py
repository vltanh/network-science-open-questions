"""Exact cycle likelihoods for finite path populations and numerical path drifts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import comb, factorial, prod


def partitions(n, low=3):
    if n == 0:
        yield ()
    for j in range(low, n+1):
        for tail in partitions(n-j, j):
            yield (j,) + tail


@cache
def match(paths):
    """Match a specified endpoint to each other endpoint in turn."""
    if not paths:
        return {(): F(1)}
    result = defaultdict(F)
    for i, j in enumerate(paths):
        if i == 0:
            rest = paths[1:]
            closed = (j,)
        else:
            rest = tuple(sorted(paths[1:i] + paths[i+1:] + (paths[0]+j,)))
            closed = ()
        for c, p in match(rest).items():
            result[tuple(sorted(c + closed))] += p * (1 if not i else 2) / (2*len(paths)-1)
    assert sum(result.values()) == 1
    return result


def weight(c):
    return F(1, prod((2*j)**h * factorial(h) for j, h in Counter(c).items()))


def boundary(paths, target):
    """Compute W by uniform permutation, retaining repeated orders as labelled."""
    total = F(0)
    for ordering in permutations(paths):
        value = F(1)
        i = 0
        for j in target:
            k, mass = 0, 0
            while mass < j:
                mass += ordering[i]
                i += 1
                k += 1
            if mass != j:
                value = F(0)
                break
            value *= F(j, k)
        total += value
    return total / factorial(len(paths))


def shifted(paths, cycles):
    n, m = sum(paths + cycles), len(paths)
    normal = F(comb(2*m, m), 4**m)
    simple = sum(weight(c) for c in partitions(n))
    answer = {}
    for c in partitions(n):
        a, h = Counter(c), Counter(cycles)
        if not h <= a:
            continue
        rest = tuple((a-h).elements())
        w = boundary(paths, rest)
        assert w == boundary(paths, rest[::-1])
        mult = prod((2*j)**k * factorial(a[j]) // factorial(a[j]-k) for j, k in h.items())
        ratio = simple * w * mult / normal
        if ratio:
            answer[c] = weight(c) * ratio / simple
    return answer


def check(paths, cycles):
    direct = {tuple(sorted(c + cycles)): p for c, p in match(paths).items()}
    assert shifted(paths, cycles) == direct


def phase():
    """Integrate x, f3, f5, f7 and the intensity of four-cycles."""
    def drift(t, y):
        x, u, v, w, _ = y
        a = 2*(1-2*t) - x
        return (-1-2*x/a, (x/a)**2-4*u/a, 4*x*u/a**2-4*v/a,
                (4*x*v+4*u*u)/a**2-4*w/a, 2*u/a**2)

    def add(y, d, h):
        return tuple(a + h*b for a, b in zip(y, d))

    def step(t, y, h):
        a = drift(t, y)
        b = drift(t+h/2, add(y, a, h/2))
        c = drift(t+h/2, add(y, b, h/2))
        d = drift(t+h, add(y, c, h))
        return add(y, [u+2*v+2*w+x for u, v, w, x in zip(a, b, c, d)], h/6)

    t, y = 0, (1, 0, 0, 0, 0)
    for exponent in range(3, 13):
        h = 10**(-exponent)
        while (nxt := step(t, y, h))[0] > 0:
            t, y = t+h, nxt
    p = [v/(1-2*t) for v in y[1:4]]
    assert all(v > 0 for v in p) and sum(p) < 1 and y[4] > 0
    print(f"T={t:.9f}   E triangles={p[0]/2:.9f}   E quadrangles={y[4]:.9f}")
    assert 0.463 < t < 0.465 and 0.079 < p[0]/2 < 0.081


if __name__ == "__main__":
    for n in range(3, 17):
        for paths in partitions(n):
            if all(x % 2 for x in paths):
                check(paths, ())
                check(paths, (4,))
    for paths, cycles in [((3, 3, 3, 5), (4, 4)), ((3, 3, 5, 7), (6,)),
                          ((3, 3, 3, 3, 5), ()), ((), (4, 4)), ((7,), (4, 6))]:
        check(paths, cycles)
    phase()
    print("Pairing probabilities, renewal weights and preformed cycle shifts agree.")
