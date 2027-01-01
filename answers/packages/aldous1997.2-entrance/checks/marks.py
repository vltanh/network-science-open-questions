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

    mass = defaultdict(Fraction)
    for outcome in product(*(arrival_bins(w, end) for w in x)):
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


def nested_graph(x, levels):
    """Reveal each component through its earliest vertex mark."""
    pairs = tuple(combinations(range(len(x)), 2))
    absent = [Fraction(1, 2 ** (x[i] * x[j])) for i, j in pairs]
    mass = defaultdict(Fraction)
    for bits in product((0, 1), repeat=len(pairs)):
        prob = prod(1 - a if b else a for a, b in zip(absent, bits))
        part = [{i} for i in range(len(x))]
        for (i, j), b in zip(pairs, bits):
            if b and part[i] != part[j]:
                component = part[i] | part[j]
                for t in component:
                    part[t] = component
        z = [sum(x[i] for i in c) for j, c in enumerate(part) if j == min(c)]
        for marks in product(*(arrival_bins(w, max(levels)) for w in x)):
            times, weights = zip(*marks)
            readings = tuple(sum(x[i] for i, c in enumerate(part)
                                 if min(times[j] for j in c) <= m) for m in levels)
            mass[readings] += prob * prod(weights)
            check_sort(z, [min(times[i] for i in c)
                           for j, c in enumerate(part) if j == min(c)], max(levels))
    return dict(mass)


def arrival_bins(w, end):
    a = Fraction(1, 2**w)
    return [(j, (1 - a) * a**(j-1)) for j in range(1, end+1)] + [(end+1, a**end)]


def check_sort(z, times, end):
    """Bound the squared distance by missed squares and ordered collisions."""
    bins = [sum(v for v, a in zip(z, times) if a == j) for j in range(1, end+1)]
    lost = sum(v*v for v, a in zip(z, times) if a > end)
    collisions = sum(z[i] * z[j] for i, j in product(range(len(z)), repeat=2)
                     if i != j and times[i] == times[j] <= end)
    a = sorted(z + [0]*end, reverse=True)
    b = sorted(bins + [0]*len(z), reverse=True)
    assert sum((u-v)**2 for u, v in zip(a, b)) <= lost + collisions


def nested_clocks(x, levels):
    """Use the first crossing at each level of one clock path."""
    end = max(levels) + sum(x)
    mass = defaultdict(Fraction)
    for sample in product(*(arrival_bins(w, end) for w in x)):
        times, weights = zip(*sample)
        path = [j - sum(w for w, a in zip(x, times) if a <= j) for j in range(end+1)]
        readings = tuple(next(j for j, value in enumerate(path) if value >= m) - m
                         for m in levels)
        mass[readings] += prod(weights)
    return dict(mass)


def nested():
    for x in [(1,), (1, 1), (1, 3, 2), (1, 2, 1, 2)]:
        levels = (3, 0, 1, 2, 1)
        direct = nested_graph(x, levels)
        assert sum(direct.values()) == 1
        assert direct == nested_clocks(x, levels)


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
    nested()
    print("Nested marking laws and the sorted increment bound passed.")
    curvature()
    hub()
    print("Scale bounds and persistent-weight formulas passed.")
