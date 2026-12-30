"""Exact comparisons of the graph recursion, matrix product and walk."""
from fractions import Fraction as F
from math import prod


def recursion(a, n):
    b = [F(0)]
    for k in range(1, n + 1):
        convolution = sum(b[i] * b[k-i] for i in range(1, k))
        b.append((int(k == 1) + a * k * convolution / 2) / (1 + a * k))
    return b


def product_rows(a, n):
    """Direct ordered matrix products, with one extra index for the cutoff."""
    row = [F(1)] + [F(0)] * (n + 1)
    yield row
    for k in range(1, n + 2):
        def entry(i, j):
            if not 1 <= j <= i + 1:
                return F(0)
            return j / (j + a*k) * prod(a*k / (s + a*k) for s in range(j+1, i+2))

        row = [sum(row[i] * entry(i, j) for i in range(k))
               for j in range(n + 2)]
        yield row


def dyck(a, n):
    """Enumerate all first passages through total n without combining paths."""
    mass = [F(0)] * (n + 1)

    def visit(k, j, prob):
        if j == 0:
            mass[k] += prob
            return
        if k < n:
            visit(k + 1, j + 1, prob * j / (j + a*k))
        visit(k, j - 1, prob * a*k / (j + a*k))

    visit(1, 1, F(1))
    return mass


def check(delta, n=22):
    a = 2 * delta
    b = recursion(a, n + 1)
    assert b[1] == 1 / (1 + a)
    assert b[2] == a / ((1 + a)**2 * (1 + 2*a))
    assert b[3] == 3*a*a / ((1 + a)**3 * (1 + 2*a) * (1 + 3*a))
    assert b[4] == (2*a**3 * (7 + 15*a)
                    / ((1+a)**4 * (1+2*a)**2 * (1+3*a) * (1+4*a)))
    rows = list(product_rows(a, n))
    assert [row[1] for row in rows] == b

    power = [F(1)] + [F(0)] * (n + 1)
    for j in range(n + 2):
        assert [row[j] for row in rows] == power
        power = [sum(b[i] * power[k-i] for i in range(k+1)) for k in range(n+2)]

    exits = [a * k * x for k, x in enumerate(b)]
    assert exits[:10] == dyck(a, 9)
    tails = [1 - sum(b[:k+1]) for k in range(n + 2)]
    for k, row in enumerate(rows):
        assert min(row) >= 0
        assert sum(row) + sum(exits[:k+1]) == 1
        assert tails[k] >= 0
        assert tails[k] == int(k == 0) + sum(exits[i]*tails[k-i] for i in range(1, k+1))
        if 0 < a <= F(1, 4):
            u = a * sum(tails[:k+1])
            assert u <= F(1, 2) and u * (1 - u) <= a
    if not a:
        assert sum(b) == b[1] == 1


if __name__ == "__main__":
    for value in [F(0), F(1, 100), F(1, 8) - F(1, 10000), F(1, 8),
                  F(1, 8) + F(1, 10000), F(1, 3), F(1)]:
        check(value)
    print("Recursion, transfer, first passage, mass and renewal comparisons passed.")
