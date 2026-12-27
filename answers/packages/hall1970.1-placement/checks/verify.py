"""Exact checks of the examples in the placement draft."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from assignment import certificate, maximum, verify


def projector(vector):
    norm = sum(x*x for x in vector)
    return [[F(x*y, norm) for y in vector] for x in vector]


def example(w, v):
    n = len(w)
    indices = range(n)
    assert sum(w) == sum(v) == sum(x*y for x, y in zip(w, v)) == 0
    p = projector([1, -1] * (n // 2))
    q = projector(w)
    z = projector(v)
    j = [[int(a == x) - F(1, n) for x in indices] for a in indices]
    high = [[j[a][x] - z[a][x] for x in indices] for a in indices]
    gram = [[q[a][x] + high[a][x] for x in indices] for a in indices]
    assert all(gram[i][i] + gram[k][k] > 2*gram[i][k] for i, k in combinations(indices, 2))

    def gain(s, t, prices=(0,)*n):
        def entry(a, b, x, y):
            return p[a][x] * (s*q[b][y] + t*high[b][y] + prices[y])

        return s + t - verify(n, entry, *certificate(n, entry))

    def discrete(plus):
        sign = [1 if i in plus else -1 for i in indices]
        return 2 - sum(sign[i]*sign[k]*gram[i][k] / n for i in indices for k in indices)

    optimum = min(discrete(plus) for plus in combinations(indices, n // 2))
    # Apply the row bound directly to the negative cost for a = 1/2.
    def negative_cost(a, b, x, y):
        return (p[a][x]/2 - j[a][x]) * gram[b][y]

    gl = -verify(n, negative_cost, *certificate(n, negative_cost))
    base = sum(gram[i][i] for i in indices) - 1
    assert gl == base + gain(1, 1)/2
    return gain, optimum


def main():
    rng = Random(1970)
    for n in range(1, 8):
        matrix = [[rng.randrange(-20, 20) for _ in range(n)] for _ in range(n)]
        assert maximum(matrix).value == max(
            sum(matrix[i][j] for i, j in enumerate(pi)) for pi in permutations(range(n))
        )
    gain, optimum = example([-1, -1, 0, 2], [3, -1, -3, 1])
    for s, t in product([0, F(1, 3), F(5, 9), F(4, 5), F(1)], repeat=2):
        s, t = F(s), F(t)
        assert gain(s, t) == min(s/3 + t/20, 5*s/12 - t/10)
    assert gain(1, F(5, 9)) == F(13, 36)
    assert gain(1, 1) == F(19, 60)
    assert optimum == F(8, 15)
    assert gain(1, 1, [F(-1, 3), 0, F(-1, 3), 0]) == optimum
    print("Fractional example", gain(1, F(5, 9)), optimum)
    for n in (8, 12, 16):
        gain, optimum = example([1, -1] + [0]*(n-2), [1, 1, -1, -1]*(n//4))
        assert gain(1, 0) == optimum == 1 - F(2, n)
        assert gain(1, 1) == F(2, n)
        print("Balanced family", n, gain(1, 1), optimum)


if __name__ == "__main__":
    main()
