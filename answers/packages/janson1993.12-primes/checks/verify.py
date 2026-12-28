"""Exact tests of the expansion, arithmetic and simultaneous digit construction."""

from fractions import Fraction as Q
from math import comb, factorial, gcd, isqrt, prod


def odd(k):
    return prod(range(1, 2*k, 2))


def term(n, j):
    return Q(-2, 3)**j * odd(2*n-j-1) / (2**n*factorial(n-2*j)*factorial(j))


def gauss(n):
    t = total = Q(odd(2*n-1), 2**n*factorial(n))
    for j in range(n//2):
        t *= (j-Q(n, 2))*(j+Q(1-n, 2))*Q(4, 3)/((j+Q(3, 2)-2*n)*(j+1))
        total += t
    return total


def algebraic(limit):
    """B² = (1 + (1-x)^(1/3) + (1-x)^(2/3)) / 3."""
    a = c = Q(1)
    b = [Q(1)]
    for n in range(1, limit+1):
        a *= (n-1-Q(1, 3))/n
        c *= (n-1-Q(2, 3))/n
        b.append(((a+c)/3-sum(b[i]*b[n-i] for i in range(1, n)))/2)
    return [-3**n*odd(n)*t for n, t in enumerate(b)]


def differential(limit):
    """Apply the differential equation following JKLP (27.13') to the expansion."""
    row = [Q(-1)]
    for n in range(1, limit+1):
        e = 1-3*(n-1)
        t = (e*(e-1)+Q(e, 2)-Q(7, 8))*row[-1]
        if n >= 2:
            t += (e+3)*(e+2)*(e+1)*row[-2]
        row.append(t*Q(4, 3*n))
    return row


def primes(limit):
    return [p for p in range(5, limit+1)
            if all(p % i for i in range(2, isqrt(p)+1))]


def valuation(n, p):
    assert n
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def level(n, q):
    return n//q + int(3*(n % q) >= q+2)


def actual(n, j, q):
    a = 2*n-j-1
    return (2*a)//q-a//q-(n-2*j)//q-j//q


def witness(n, p):
    """Choose one j that attains the lower bound at every power of p."""
    def split(r, q, b):
        d = (3 if 3*r >= q+2 else 1)-b
        assert d >= 1 and 3*r <= d*q+1
        if q == p:
            j = (r+b*p)//2
        else:
            x = q//p
            e, t = divmod(r, x)
            gap = d*p-3*e
            c = int(gap == 2 and 3*t >= x+2)
            w = e+b*p-c
            assert 0 <= w < 2*p
            j = split(t, x, c)+(w//2)*x
        m = r+b*q-2*j
        assert 0 <= j < q and 0 <= m < q and m+3*r <= d*q+1
        return j

    power = p
    while power <= 4*n:
        power *= p
    return split(n, power, 0)


def exponent(n, p):
    j = witness(n, p)
    assert 0 <= j <= n//2
    e, q = 0, p
    while q <= 4*n:
        k, r = divmod(n, q)
        assert actual(n, j, q) == level(n, q)
        inside = 3*r >= q+2 and 2*r < q
        assert inside == ((2*k+1)*q > 2*n and (3*k+1)*q+2 <= 3*n)
        assert level(n, q) == (2*n)//q - n//q + int(inside)
        e += level(n, q)
        q *= p
    return e


def main():
    limit = 100
    values = algebraic(limit)
    assert differential(limit) == values
    assert values[1:6] == [Q(1, 2), Q(11, 8), Q(175, 16),
                           Q(19005, 128), Q(735735, 256)]
    for n in range(1, limit+1):
        terms = [term(n, j) for j in range(n//2+1)]
        a = values[n]
        assert a > 0 and a == gauss(n) == sum(terms)
        denominator = 2**(n+valuation(factorial(n), 2))
        assert a.denominator == denominator
        scaled = [t*denominator for t in terms]
        assert all(t.denominator == 1 for t in scaled)
        k = n//2
        v = valuation(comb(2*k, k), 3)
        assert valuation(a.numerator, 3) == v
        assert [j for j, t in enumerate(scaled) if t.numerator % 2] == [0]
        assert [j for j, t in enumerate(scaled) if valuation(t.numerator, 3) == v] == [k]
        common = 3**v
        for p in primes(4*n):
            e = exponent(n, p)
            assert (e > 0) == (p <= 3*n-2)
            assert e == min(valuation(t.numerator, p) for t in scaled)
            common *= p**e
        assert gcd(*(t.numerator for t in scaled)) == common
        if n <= 6:
            print("n =", n, "coefficient", a, "gcd", common,
                  "residual", a.numerator//common)
    for p in (5, 7, 11, 13, 17, 19, 23, 97):
        for n in range(1, 3001):
            exponent(n, p)
        for n in (p**19-1, p**20, p**27+1, (p**61+1)//2):
            exponent(n, p)
    print("Exact expansion, denominator, common factors and digit witnesses passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions to run the checks")
    main()
