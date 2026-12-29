"""Exact endpoint and half-excess checks. Run with Python 3.11 or later."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, factorial


@cache
def partitions(v, n):
    """Blocks of size at least three, split by the size of the block of slot 1."""
    if v == 0:
        return int(n == 0)
    if n < 3 * v:
        return 0
    return sum(comb(n - 1, i - 1) * partitions(v - 1, n - i)
               for i in range(3, n + 1))


def brute(v, n):
    """Assignments of labelled slots to labelled vertices."""
    return Q(sum(all(word.count(i) >= 3 for i in range(v))
                 for word in product(range(v), repeat=n)), factorial(v))


def kernels(v, m, h):
    if min(v, m, h) < 0:
        return Q(0)
    return Q(partitions(v, 2*m + h), 2**m * factorial(m))


@cache
def poly(r, d):
    """Evaluate [z^d] F(z)^(2r-d) by the generalized binomial theorem."""
    a = 2*r - d
    coeff = [Q(6 * 4**j, factorial(j+3)) for j in range(d+1)]
    power = [Q(1)] + [Q(0)] * d
    val = Q(0)
    choose = Q(1)
    for i in range(d+1):
        val += choose * power[d]
        choose *= Q(a-i, i+1)
        power = [sum(coeff[j] * power[k-j] for j in range(1, k+1))
                 for k in range(d+1)]
    return val


def gamma(n):
    """Rational factor of Gamma(1+n/2), omitting sqrt(pi) for odd indices."""
    if n % 2 == 0:
        return Q(factorial(n//2))
    j = (n+1)//2
    return Q(factorial(2*j), 4**j * factorial(j))


def caputo(a):
    """Coefficients use 1/sqrt(pi) on odd powers of sqrt(x)."""
    return [x * gamma(i+1) / gamma(i) for i, x in enumerate(a[1:])]


def tree_mark(table, h):
    """Apply vertex marking in the decorated kernel basis."""
    out = {}
    for (v, m), value in table.items():
        out[v, m] = out.get((v, m), 0) + v * value
        out[v+1, m+1] = out.get((v+1, m+1), 0) + (m+h+Q(1, 2)) * value
    return {key: value for key, value in out.items() if value}


def run():
    for v in range(4):
        for n in range(10):
            assert brute(v, n) == partitions(v, n)
    for v in range(11):
        for d in range(13):
            r = Q(v+d, 2)
            expected = Q(factorial(3*v+d), 6**v * 4**d * factorial(v)) * poly(r, d)
            assert expected == partitions(v, 3*v+d)
        a = [partitions(v, i) / gamma(i) for i in range(70)]
        for h in range(10):
            for m in range(28):
                e = kernels(v, m, h)
                assert a[2*m] / 2**m == e
                assert kernels(v, m, h+2) == 2 * (m+1) * kernels(v, m+1, h)
                assert kernels(v, m, h+1) == (
                    v * e + (m+h-Q(1, 2)) * kernels(v-1, m-1, h)
                    + comb(h, 2) * kernels(v-1, m, h-2))
            a = caputo(a)
    for r in (Q(j, 2) for j in range(-2, 13)):
        for d in range(11):
            p = poly(r, d) + (Q(4, 3) * poly(r, d-1) if d else 0)
            assert (6*r+3-2*d) * poly(r+Q(1, 2), d) == (6*r+3-3*d) * p
    for r in range(11):
        table = {(v, v+r): kernels(v, v+r, 0) for v in range(2*r+1)}
        for h in range(2):
            table = tree_mark(table, h)
            expected = {(v, v+r): kernels(v, v+r, h+1) for v in range(2*r+h+2)}
            assert table == {k: val for k, val in expected.items() if val}
        closed = {(v, m+1): w / (2*m+2) for (v, m), w in table.items()}
        assert closed == {(v, v+r+1): kernels(v, v+r+1, 0) for v in range(1, 2*r+3)}
    marked = tree_mark({(1, 1): Q(1, 2), (2, 2): Q(5, 4)}, 2)
    assert marked[3, 3] == Q(45, 8)
    assert kernels(1, 0, 3) == 1
    assert kernels(3, 3, 3) == Q(35, 6)
    assert kernels(3, 3, 3) - marked[3, 3] == Q(5, 24)
    print('Exact checks passed. First one-end, two-end and closed rows:')
    for h in (1, 2):
        print(h, [str(kernels(v, v, h)) for v in range(1, h+1)])
    print(0, [str(kernels(v, v+1, 0)) for v in (1, 2)])


if __name__ == '__main__':
    run()
