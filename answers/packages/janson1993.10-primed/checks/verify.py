"""Exact checks for the column solution of the primed recurrence."""

from fractions import Fraction as Q
from math import factorial, prod


def direct(R):
    """Equations (7.24) and (7.25), including the outer a' entry."""
    e = {(0, 0): Q(1)}
    a = {}
    for r in range(R+1):
        for d in range(2*r+2):
            x = 3*r - d + Q(1, 2)
            if r > 0 and d <= 2*r:
                rhs = ((x-1)*a.get((r-1, d), 0)
                       - x*a.get((r-1, d-1), 0))/2
                e[r, d] = (rhs+(2*r+1-d)*e.get((r, d-1), 0))/(3*r-d)
            a[r, d] = x*e.get((r, d), 0) - (x+1)*e.get((r, d-1), 0)
    return e


def product(a, b, n):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(n+1)]


def series(n):
    v = [Q(1)] + [Q(0)]*n
    j = v.copy()
    sq = v.copy()
    for d in range(1, n+1):
        rhs = 4*sum(v[i]*sq[d-1-i] for i in range(d))
        rhs += 12*(sq[d-2] if d >= 2 else 0) - 12*j[d-1]
        cross = sum(j[i]*j[d-i] for i in range(1, d))
        j[d] = (rhs-3*cross)/6
        sq[d] = 2*j[d]+cross
        v[d] = 3*j[d]/(3+d)
    assert sq == product(j, j, n)
    return v, j


def factor(r, d):
    e, j = 3*r-d, 2*r-d
    return Q(factorial(2*e), 2**(5*r)*3**j*factorial(e)*factorial(j))


def main(R=18):
    e = direct(R)
    assert [e[1, d] for d in range(3)] == [Q(5, 24), -Q(7, 24), Q(1, 12)]
    assert e[2, 4] == Q(1, 288)
    assert e[3, 6] == -Q(139, 51840)
    n = 2*R
    v, j = series(n)
    row = j
    for k in range(n+1):
        for r in range(R+1):
            d = 2*r-k
            if d >= 0:
                assert e[r, d] == factor(r, d)*row[d]
        row = product(row, v, n)
    for r in range(1, R+1):
        assert sum(e[r, d] for d in range(2*r+1)) == 0
    v[0] -= 1
    basis = [j]
    for _ in range(n):
        basis.append(product(v, basis[-1], n))
    for d in range(n+1):
        def column(x):
            return sum(basis[k][d]*prod(x-i for i in range(k))/factorial(k)
                       for k in range(d+1))

        assert basis[d][d] == (-1)**d
        if d:
            assert column(-Q(d, 3)-1) == 0
        for r in range((d+1)//2, R+1):
            assert factor(r, d)*column(Q(2*r-d)) == e[r, d]
    print("Direct recurrence, column coefficients, endpoints and roots passed.")
    print("V:", *[Q(1), *v[1:7]])
    print("J:", *j[:7])


if __name__ == "__main__":
    main()
