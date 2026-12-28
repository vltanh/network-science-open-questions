"""Exact checks for the stopping transform, using Cayley coefficients directly."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod

# A finite test is a dictionary of coefficients of w^r (1-T)^b.


def collect(items):
    result = defaultdict(Q)
    for key, value in items:
        result[key] += value
    return {key: val for key, val in result.items() if val}


def add(*fs):
    return collect(item for f in fs for item in f.items())


def scale(f, c):
    return collect((key, c*a) for key, a in f.items())


def times(f, g):
    return collect(((r+s, b+c), a*d)
                   for (r, b), a in f.items() for (s, c), d in g.items())


def atom(r=0, b=0):
    return {(r, Q(b)): Q(1)}


def tree(j=1):
    return {(0, Q(i)): Q((-1)**i * comb(j, i)) for i in range(j+1)}


def D(f):
    return collect(((r, b-j), a*b*t) for (r, b), a in f.items()
                   for j, t in [(1, 1), (2, -1)])


def J(f):
    return add(D(f), times(f, times(atom(-1), tree())))


def G(f):
    rows = collect(((r, c), a*m) for (r, b), a in f.items()
                   for c, m in [(b-1, 1+2*b), (b, -1-2*r-2*b)])
    return add(rows, times(atom(1), D(D(f))))


def binomial(b, k):
    return prod((b-i for i in range(k)), start=Q(1)) / factorial(k)


def coeff(f, r, k):
    return sum(a*(-1)**k*binomial(b, k) for (s, b), a in f.items() if s == r)


def convolve(f, g):
    return tuple(sum(f[i]*g[j-i] for i in range(j+1)) for j in range(len(f)))


@cache
def powers(n):
    t = [Q(0)] + [Q(j**(j-1), factorial(j)) for j in range(1, n+1)]
    u = [Q(0)] + [t[j]/j for j in range(1, n+1)]
    ts, us = [(Q(1),)+(Q(0),)*n], [(Q(1),)+(Q(0),)*n]
    for _ in range(n):
        ts.append(convolve(ts[-1], t))
        us.append(convolve(us[-1], u))
    return ts, us


@cache
def expansion(n, b):
    ts, us = powers(n)
    coefficients = [(-1)**j * binomial(b, j) for j in range(n+1)]
    test = [sum(coefficients[j]*ts[j][k] for j in range(k+1)) for k in range(n+1)]
    return tuple(Q(factorial(n), factorial(j))
                 * sum(test[k]*us[j][n-k] for k in range(n+1)) for j in range(n+1))


def exponential_row(n, f):
    return collect((n+r-j, a*c) for (r, b), a in f.items()
                   for j, c in enumerate(expansion(n, b)))


def response(n, f):
    return sum((Q(2**(m-1) * factorial(m-1), n**(2*m)) * a
                for m, a in exponential_row(n, f).items() if m > 0), start=Q(0))


def unit(j):
    """JKLP (25.22), using the compensated minimum-degree-three kernel count."""
    assert j > 0
    series = [Q(0)] * (6*j+1)
    series[0] = Q(1)
    degrees = [Q(i >= 3, factorial(i)) for i in range(6*j+1)]
    u = {}
    for a in range(1, 2*j+1):
        series = convolve(series, degrees)
        e = j + a
        c = prod(range(1, 2*e, 2)) * series[2*e] / factorial(a)
        u = add(u, scale(times(atom(j, -e-Q(3, 2)), tree(a)), 2*e*c))
    return u


def marked(j):
    p = unit(j)
    for i in range(j):
        p = scale(add(J(p), scale(p, -i)), Q(1, i+1))
    return p


def mod(a, p):
    return a.numerator * pow(a.denominator, -1, p) % p


def prime_test(f, p, s):
    a, b = exponential_row(s, f), exponential_row(p+s, f)
    assert not a or min(a) >= 0 and max(a) < p
    rhs = collect(list(a.items()) + [(p+j, s*x) for j, x in a.items()])
    assert all(mod(b.get(i, 0) - rhs.get(i, 0), p) == 0 for i in b.keys() | rhs.keys())
    assert mod(response(s+p, f) - response(s, f) + Q(a.get(0, 0), s), p) == 0


def project(f, gamma):
    """Project a test vanishing at T=0 in one exponent class."""
    rows = defaultdict(dict)
    for (r, b), a in f.items():
        i = b - gamma
        assert i.denominator == 1
        rows[r][int(i)] = a

    def moment(j):
        if j < 0:
            return Q(1) / prod(gamma+2*i+1 for i in range(j, 0))
        return prod((gamma+2*i+1 for i in range(j)), start=Q(1))

    ans = []
    for r, cs in rows.items():
        assert sum(cs.values()) == 0
        subtotal = Q(0)
        for i in range(min(cs), max(cs)+1):
            subtotal += cs.get(i, 0)
            if (i+1) % 2 == 0:
                j = (i+1)//2
                ans.append((r+j, subtotal * moment(j)))
    return collect(ans)


def division(gamma):
    h = add(*(scale(atom(i, gamma-i), i+7) for i in range(-4, 6)))
    assert not project(J(h), gamma)
    v = times(tree(), h)
    m = project(v, gamma)
    expected = collect([(j, -(2*j+gamma+1)*x) for j, x in m.items()]
                       + [(j-1, x) for j, x in m.items()] + [(0, gamma+1)])
    assert project(G(add(atom(0, gamma), v)), gamma) == expected
    for z in [Q(-2), Q(1, 3), Q(1)]:
        f, g = D(D(h)), add(D(h), scale(h, -z))
        assert scale(add(f, scale(D(g), -1), scale(g, -z)), 1/z**2) == h
    assert G(J(h)) == J(G(h))


def main():
    for gamma in [Q(0), Q(1, 2), Q(2, 3)]:
        division(gamma)
        for p in [7, 11]:
            for s in range(1, 4):
                prime_test(add(atom(0, gamma), times(atom(-2, gamma-3), tree(2)),
                               atom(1, gamma+1)), p, s)
        for r in range(-3, 4):
            h = atom(r, gamma-1)
            # On a signed monomial, the initial boundary is e^z times
            # a polynomial of degree at most twice the negative w order.
            for n in range(1, 11):
                val = response(n, G(h))
                assert val == exponential_row(n, h).get(0, 0)
                assert response(n, J(h)) == n * response(n, h)
    for j in range(1, 6):
        p, u = marked(j), unit(j)
        assert all(0 <= r <= j for r, b in p)
        assert all(coeff(p, r, a) == 0 for r in range(j+1) for a in range(j))
        negative = scale(G(times(atom(-j), tree(j))), Q(1, factorial(j)))
        for n in range(1, 11):
            assert response(n, u) == 1
            assert response(n, p) == response(n, negative) == comb(n, j)
    assert not response(1, atom())
    assert response(2, atom()) == Q(1, 4)
    print("Cayley extraction, prime shift, Laurent division and marked columns passed.")


if __name__ == "__main__":
    main()
