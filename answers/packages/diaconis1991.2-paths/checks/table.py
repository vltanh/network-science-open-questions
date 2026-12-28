"""Exact floating-variable rounding on small Johnson graphs."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial


def geodesics(x, y):
    for left in permutations(x - y):
        for right in permutations(y - x):
            w = x
            path = []
            for a, b in zip(left, right):
                path.append((w, a, b))
                w = (w - {a}) | {b}
            yield tuple(path)


def subtract(row, mult, pivot):
    for i, x in pivot.items():
        row[i] = row.get(i, 0) - mult * x
        if row[i] == 0:
            del row[i]


def dependency(columns):
    """Return a relation among columns by exact elimination."""
    pivots = {}
    for i, row in columns:
        coeff = {i: 1}
        while row:
            j = min(row)
            if j not in pivots:
                pivots[j] = row, coeff
                break
            pivot, rep = pivots[j]
            mult = Fraction(row[j], pivot[j])
            subtract(row, mult, pivot)
            subtract(coeff, mult, rep)
        else:
            return coeff
    raise AssertionError("The row bound implies a nonzero kernel.")


def loads(paths, weights):
    out = Counter()
    for i, p in weights.items():
        for edge in paths[i]:
            out[edge] += len(paths[i]) * p
    return out


def table(n, k):
    vertices = [frozenset(s) for s in combinations(range(n), k)]
    paths, demand, arc = [], {}, {}
    p = {}
    for x in vertices:
        for y in vertices:
            for path in geodesics(x, y):
                i = len(paths)
                paths.append(path)
                demand[i] = (x, y)
                p[i] = Fraction(1, factorial(len(path))**2)
                for e in path:
                    arc.setdefault(e, len(vertices)**2 + len(arc))
    target = comb(n-2, k-1)
    assert len(arc) == len(vertices) * k * (n-k)
    assert set(loads(paths, p).values()) == {target}
    blocks = {pair: i for i, pair in enumerate(dict.fromkeys(demand.values()))}
    retained_rows = False
    while len(p) > len(blocks):
        room = loads(paths, {i: 1-x for i, x in p.items()})
        heavy = {e for e, r in room.items() if r > k*k}
        retained_rows |= bool(heavy)
        assert len(heavy) < len(p) - len(blocks)
        v = dependency((i, {blocks[demand[i]]: 1,
                            **{arc[e]: len(paths[i]) for e in paths[i] if e in heavy}})
                       for i in p)
        factor = min(p[i] / z for i, z in v.items() if z > 0)
        old = loads(paths, p)
        for i, z in v.items():
            p[i] -= factor * z
            assert 0 <= p[i] <= 1
            if not p[i]:
                del p[i]
        new = loads(paths, p)
        assert all(old[e] == new[e] for e in heavy)
    assert set(p.values()) == {1}
    assert len({demand[i] for i in p}) == len(blocks)
    final = loads(paths, p)
    assert max(final.values()) <= target + k*k
    if k == 2 and n % 2 == 0:
        assert all(final[e] % 2 == 1 for e in arc)
        assert max(final.values()) > target
    return retained_rows


if __name__ == "__main__":
    table(2, 1)
    table(4, 2)
    assert table(5, 2)
    assert table(6, 2)
    print("Verified the fractional loads, preserved rows and rounded path bounds.")
