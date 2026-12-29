"""Small exact graph, collision and transfer checks using the standard library."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod

half = F(1, 2)


def graphs(n):
    pairs = tuple(combinations(range(n), 2))
    for bits in product((0, 1), repeat=len(pairs)):
        g = [[0] * n for _ in range(n)]
        for (i, j), bit in zip(pairs, bits):
            g[i][j] = g[j][i] = bit
        yield g


def square(w):
    n = len(w)
    return [[F(sum(w[i][k] * w[k][j] for k in range(n)), n)
             for j in range(n)] for i in range(n)]


def mean2(w):
    return F(sum(sum(row) for row in w), len(w) ** 2)


def center(w, c):
    return [[v - c for v in row] for row in w]


def norm2(w):
    return mean2([[v * v for v in row] for row in w])


def q(w):
    return norm2(square(center(w, half)))


def defect(w):
    return norm2(center(square(w), half ** 2))


def gluing():
    for n in range(1, 5):
        for g in graphs(n):
            four = sum(g[i][a] * g[j][a] * g[i][b] * g[j][b]
                       for i, j, a, b in product(range(n), repeat=4))
            assert defect(g) == F(four, n ** 4) - half * mean2(square(g)) + half ** 4
            assert q(g) > 0
            for i, j in product(range(n), repeat=2):
                if i != j:
                    count = sum(g[i][k] * g[k][j] for k in range(n) if k not in (i, j))
                    assert square(g)[i][j] == F(count, n)


def collisions():
    # Sample the graph by conditioning on the vertex types.
    w = [[F(1, 8), F(1, 3)], [F(1, 3), F(5, 6)]]
    n = 4
    mass = eq = em = 0
    for g in graphs(n):
        prob = sum(prod(w[t[i]][t[j]] if g[i][j] else 1 - w[t[i]][t[j]]
                        for i, j in combinations(range(n), 2))
                   for t in product(range(2), repeat=n)) / 2 ** n
        mass += prob
        eq += prob * q(g)
        em += prob * defect(g)
    assert mass == 1
    assert abs(eq - q(w)) <= F(6, n)
    assert abs(em - defect(w)) <= F(6 + 2 * 3, n)


def spins():
    x = F(3, 7)
    b = F(5, 8)
    spins = (-1, 1)
    for a in range(2, 7):
        for i, j in product(spins, repeat=2):
            value = 0
            for inner in product(spins, repeat=a-1):
                path = (i, *inner, j)
                value += prod(b * (1 - x * u * v) for u, v in zip(path, path[1:]))
            assert value / 2 ** (a-1) == b ** a * (1 + (-x) ** a * i * j)
    for a, r in product(range(2, 9), range(1, 5)):
        for s in (2*r, 2*r + 1, 4*r):
            def sides(t):
                return [(1 + sign*t**a)**r * (1 - sign*t**(a+1))**s
                        for sign in spins]

            low, high = F(1, 4*s), F(3, 5)
            assert sides(low)[0] <= sides(low)[1]
            assert sides(high)[0] >= sides(high)[1]
            for _ in range(20):
                mid = (high + low) / 2
                if sides(mid)[0] < sides(mid)[1]:
                    low = mid
                else:
                    high = mid
            e = a*r + (a+1)*s
            assert b * (1 + high) <= 1
            assert b**e * sides(high)[0] >= half**e


def components():
    # Edge and two-edge path with roots in different components.
    for i, j in product(range(2), repeat=2):
        assert sum(i == a and j == b == c for a, b, c in product(range(2), repeat=3)) == 1
    # Two leaves of a path in one component.
    w = [[1, 0], [0, 1]]
    assert mean2(square(w)) == half ** 2 and defect(w) > 0


if __name__ == "__main__":
    gluing()
    collisions()
    spins()
    components()
    print("Rooted density checks passed.")
