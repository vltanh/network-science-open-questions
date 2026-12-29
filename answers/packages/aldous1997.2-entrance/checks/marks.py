"""Compare the component and clock laws at q = log(2) and s = m log(2)."""

from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def graph_law(x, m):
    """Add a source of weight m and enumerate all independent bond states."""
    z = (m,) + x
    vertices = range(len(z))
    pairs = list(combinations(vertices, 2))
    absent = [Fraction(1, 2 ** (z[i] * z[j])) for i, j in pairs]
    mass = defaultdict(Fraction)
    for bits in product((0, 1), repeat=len(pairs)):
        p = prod(1 - a if bit else a for a, bit in zip(absent, bits))
        if not p:
            continue
        graph = [set() for i in vertices]
        for bit, (i, j) in zip(bits, pairs):
            if bit:
                graph[i].add(j)
                graph[j].add(i)
        seen = {0}
        pending = [0]
        while pending:
            for j in graph[pending.pop()] - seen:
                seen.add(j)
                pending.append(j)
        mass[sum(z[i] for i in seen) - m] += p
    return dict(mass)


def clock_law(x, m):
    """The ceil of each arrival time suffices for every possible service end."""
    end = m + sum(x)

    def buckets(weight):
        a = Fraction(1, 2**weight)
        return [(j, (1 - a) * a**(j-1)) for j in range(1, end+1)] + [
            (end+1, a**end)
        ]

    mass = defaultdict(Fraction)
    for outcome in product(*(buckets(w) for w in x)):
        a, weights = zip(*outcome)
        prob = prod(weights)
        horizon = m
        for _ in range(len(x)+1):
            nxt = m + sum(w for w, t in zip(x, a) if t <= horizon)
            if nxt == horizon:
                break
            assert horizon < nxt <= end
            horizon = nxt
        else:
            raise AssertionError("queue failed to stabilize")
        for u in range(horizon):
            assert m + sum(w for w, t in zip(x, a) if t <= u) > u
        mass[horizon - m] += prob
    return dict(mass)


def curvature():
    with localcontext() as ctx:
        ctx.prec = 70
        z = [Decimal(a) for a in ("0", "1e-8", "0.1", "1", "2", "32", "100")]
        for y in combinations_with_replacement(z, 3):
            scale = sum(v * min(v, 1)**2 for v in y)
            d = lambda u: sum(v * (1 - (-u*v).exp()) for v in y) - 7*u
            cost = sum(v*v for v in y) - 7 - d(1)
            assert scale <= 4 * (2*d(1) - d(2))
            assert 0 <= cost <= sum(v**3 for v in y) <= (1+scale)**2 * scale


def hub():
    # n = k^3, weights 1/k^2 repeated n times and an extra a/k.
    for a in (1, 2, 10):
        for k in (10, 100, 1000):
            s = Fraction(k + a*a, k**2)
            z = Fraction(1 + a**3, k**3)
            assert z/s**3 == (1+a**3) * Fraction(k, k+a*a)**3
            assert Fraction(a, k) / s == a * Fraction(k, k+a*a)
            assert k - 1/s == a*a * Fraction(k, k+a*a)


if __name__ == "__main__":
    for length in range(1, 5):
        for x in combinations_with_replacement((1, 2), length):
            for m in (0, 1, 2):
                direct = graph_law(x, m)
                assert sum(direct.values()) == 1
                assert direct == clock_law(x, m), (x, m)
    print("Exact laws of marked component mass agree.")
    curvature()
    hub()
    print("Scale bounds and persistent-weight formulas passed.")
