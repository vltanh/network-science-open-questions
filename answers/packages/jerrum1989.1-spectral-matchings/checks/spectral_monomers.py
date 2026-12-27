"""Exact interpolation and cavity identities for symmetric weighted graphs."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations


def check(side, bip):
    n = 2 * side
    vertices = frozenset(range(n))
    matrix = [[(1 + (i + 3 * j) % side) if i < side and j >= side else
               (1 + (j + 3 * i) % side) if j < side and i >= side else 0
               for j in vertices] for i in vertices] if bip else [
        [min((i - j) % n, (j - i) % n) for j in vertices] for i in vertices]
    assert len(set(map(sum, matrix))) == 1
    t = Fraction(3, 11)
    u = Fraction(5, 13)
    a = [[(1 - t) * p / sum(row) for p in row] for row in matrix]

    def uniform(i, j):
        if bip:
            return t / side if (i < side) != (j < side) else 0
        return t / (n - 1) if i != j else 0

    @lru_cache(None)
    def pair(s):
        if not s:
            return Fraction(1)
        x = min(s)
        return sum((a[x][z] + uniform(x, z)) * pair(s - {x, z})
                   for z in s - {x})

    @lru_cache(None)
    def poly(s):
        if not s:
            return Fraction(1),
        x = min(s)
        p = [0, *poly(s - {x})]
        for z in s - {x}:
            for i, f in enumerate(poly(s - {x, z})):
                p[i] += a[x][z] * f
        return tuple(p)

    def moment(j):
        value = Fraction(1)
        for i in range(j):
            value *= t * (i + 1) / side if bip else t * (2 * i + 1) / (n - 1)
        return value

    @lru_cache(None)
    def partition(s):
        return sum(v * u ** i for i, v in enumerate(poly(s)))

    def vacancy(s, i):
        return partition(s - {i}) / partition(s)

    for k in range(0, n + 1, 2):
        for sub in combinations(vertices, k):
            s = frozenset(sub)
            if not bip or sum(i < side for i in s) * 2 == k:
                assert pair(s) == sum(moment(i // 2) * w for i, w in enumerate(poly(s)))
            if k < 2:
                continue
            x, z = sub[:2]
            delta = vacancy(s - {x}, z) - vacancy(s, z)
            expression = (a[z][x] * vacancy(s - {z}, x)
                          - sum(a[z][w] * (vacancy(s - {x, z}, w) - vacancy(s - {z}, w))
                                for w in s - {x, z}))
            assert delta == vacancy(s - {x}, z) * vacancy(s, z) * expression


if __name__ == "__main__":
    for side in (4, 5):
        for bip in (False, True):
            check(side, bip)
    print("Gamma interpolation and cavity checks passed.")
