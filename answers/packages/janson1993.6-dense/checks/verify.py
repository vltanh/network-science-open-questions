"""Checks for the joint coefficient law, pendant expansion and limit parameters."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import comb, exp, factorial, isclose, log, prod


def counts(n, edges):
    """Return the tree count and the number of vertices outside the kernel."""
    d = [0] * n
    for i, j in edges:
        d[i] += 1
        d[j] += 1
    while 1 in d:
        v = d.index(1)
        for i, j in edges:
            if (i == v and d[j]) or (j == v and d[i]):
                d[i] -= 1
                d[j] -= 1
                break
        else:
            raise AssertionError("Unmatched leaf")
    r = sum(max(0, x-2) for x in d) // 2
    return n - len(edges) + r, sum(x < 3 for x in d)


def direct(n, m):
    out = Counter()
    pairs = list(combinations_with_replacement(range(n), 2))
    for edges in combinations_with_replacement(pairs, m):
        number = (factorial(m) * 2**sum(i != j for i, j in edges)
                  // prod(factorial(k) for k in Counter(edges).values()))
        out[counts(n, edges)] += number
    return out


def decoration(n, trees, e, k):
    """Return 2^k k! times [z^k] exp(nz) (1-z/2)^trees (1-z)^(.5-e)."""
    a = 2*n - trees + 2*e - 1
    b = -6*n + 2*trees - 2*e + 1
    u, v, w = 0, 0, 1
    for i in range(k):
        u, v, w = v, w, (a+3*i)*w + i*(b-2*i+2)*v + 4*n*i*(i-1)*u
    return w


def joint(n, m):
    """Integer counts of endpoint histories via the two coefficient factors."""
    out = Counter()
    row = [1] + [0] * (2*m)
    fact = [factorial(k) for k in range(n+1)]
    for v in range(n+1):
        if v:
            old, row = row, [0] * (2*m+1)
            for i in range(3*v, 2*m+1):
                row[i] = v * (row[i-1] + comb(i-1, 2) * old[i-3])
        for t in range(n-v+1):
            k = n-v-t
            e = m-k
            if e < 0 or not row[2*e]:
                continue
            weight = (comb(m, k) * fact[n] // (fact[t] * fact[v])
                      * row[2*e] * decoration(n, t, e, k))
            assert weight >= 0
            if weight:
                out[t, n-v] = weight
    assert sum(out.values()) == n**(2*m)
    return out


def pendant(n, m):
    """Independent expectations times the number of histories."""
    trees, missing = Q(0), 0
    for s in range(min(n-1, m)+1):
        d = s + 1
        k = 2*(m-s)
        mult = n * comb(n-1, s) * factorial(m) // factorial(m-s) * 2**s

        def power(r, a, j):
            return comb(r, j) * a**(r-j) if 0 <= j <= r else 0

        def root(j):
            if s == 0:
                return int(j == 0)
            return (-1)**j * (power(s-1, d, j) + power(s-1, d, j-1))

        term = [sum(root(i)*power(k, n-d, j-i) for i in range(j+1))
                for j in range(3)]
        trees += Q(mult * term[0], d)
        missing += mult * sum(term)
    return trees, missing


def check_means(n, m, law):
    assert (sum(t * y for (t, w), y in law.items()),
            sum(w * y for (t, w), y in law.items())) == pendant(n, m)


def matrix(c, q):
    """Exact arithmetic on input parameters, without a conjugacy assumption."""
    x, a, p = 1-q, c-q, q/c
    u, v, b = p*(1-q/2), 1-p*(1+a+a*a/2), x*a*a/(2*c)
    assert b == c/2 - 1 + u + v
    assert 2*(c/2-1+u)-v == (3*(c-1)**2-3*x*x-x*a*a)/(2*c)
    A = a*a*(1-p)+2*b-4*b*b/v
    B = u*q/(2*x*(1-q/2)**2) + v*q/x**3 + b*q*(1+q)/x**4
    d, s, t = 2*b/v-2, 1/(1-q/2)+q/x**2, 1/x**2
    p11 = 1/u - 1/b + 4/A + s*s/B
    p12 = -1/b - 2*d/A + s*t/B
    p22 = 1/v - 1/b + d*d/A + t*t/B
    assert p11*p22 - p12*p12 == c/(x*u*v*A*B)


def poisson(k, mean):
    return exp(-mean) * mean**k / factorial(k)


def example(n):
    m = round(n*log(n)/2)
    c = 2*m/n
    lo, hi = 0.0, 1.0
    for _ in range(70):
        q = (lo + hi) / 2
        if q*exp(-q) < c*exp(-c):
            lo = q
        else:
            hi = q
    assert isclose(q*exp(-q), c*exp(-c), rel_tol=1e-13)
    lam = c-q
    u = q/c*(1-q/2)
    w = q/c*(1+lam+lam**2/2)
    law = joint(n, m)
    check_means(n, m, law)
    total = n**(2*m)
    tv = 1-sum(min(k/total, poisson(t, n*u)*poisson(r, n*w))
               for (t, r), k in law.items())
    print(f"n={n} m={m} c={c:.5f} distance={tv:.8f}")


def main():
    for n in range(1, 5):
        for m in range(8):
            law = joint(n, m)
            assert direct(n, m) == law
            check_means(n, m, law)
    for n in (2, 5, 9, 15):
        for m in (n-1, n, n+1, 2*n, 7*n, 100*n):
            check_means(n, m, joint(n, m))
    for c in [Q(5, 4), Q(2), Q(6), Q(27, 2)]:
        for q in [Q(1, 3), Q(2, 5), Q(1, 111), Q(5, 6)]:
            matrix(c, q)
    print("Joint law, root expectations and determinant passed.")
    for n in (16, 32, 64, 128):
        example(n)


if __name__ == "__main__":
    main()
