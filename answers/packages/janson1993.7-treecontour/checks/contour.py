"""Exact small graph counts, then floating point diagnostics for the contour theorem."""

import cmath
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import (comb, exp, factorial as fac, fsum, lgamma, log, log1p,
                  pi, prod)


def graph(n, m, simple):
    if simple:
        return F(comb(comb(n, 2), m), fac(n))
    return F(n**(2*m), fac(n)*2**m*fac(m))


def pairs(m):
    return fac(2*m) // (2**m * fac(m))


def lifted(n, m, k, simple):
    j, l, c = n-k, m-k, F(2*m, n)
    d = F(1)
    if simple:
        d = prod(F(j*j-j-2*i, j*j) for i in range(l)) if j else int(l == 0)
    weight = F(fac(n)*pairs(l), fac(j)*pairs(m)) * d
    dilation = (c*j/(2*l))**(2*l) if l else F(1)
    result = (F(pairs(m), fac(n)) * weight * dilation *
              (2*l/c)**(2*l) / fac(2*l))
    assert result == graph(j, l, simple)
    return result


def exponentials(v):
    """Coefficient arrays of exp(V) and exp(-V)."""
    plus, minus = [F(1)], [F(1)]
    for k in range(1, len(v)):
        plus.append(sum(i*v[i]*plus[k-i] for i in range(1, k+1))/k)
        minus.append(-sum(i*v[i]*minus[k-i] for i in range(1, k+1))/k)
    return plus, minus


def fragment_mass(n, edges):
    labels = list(range(n))
    for a, b in edges:
        x, y = labels[a], labels[b]
        labels = [x if z == y else z for z in labels]
    order = Counter(labels)
    size = Counter(labels[a] for a, _ in edges)
    return sum(j for tag, j in order.items() if j == size[tag])


def enumerate_graphs(n, m, simple):
    choose = combinations if simple else combinations_with_replacement
    counts = [F(0) for _ in range(n+1)]
    for edges in choose(list(choose(range(n), 2)), m):
        loops = sum(a == b for a, b in edges)
        den = (2**loops)*prod(fac(r) for r in Counter(edges).values())
        counts[fragment_mass(n, edges)] += F(1, fac(n)*den)
    return counts


def exact_checks(simple):
    r = 3 if simple else 1
    for n in range(1, 7 if simple else 5):
        v = [F(0)] + [sum((F(j**i, 2*j*fac(i)) for i in range(j-r+1)), F(0))
                      for j in range(1, n+1)]
        plus, minus = exponentials(v)
        for m in range(1, comb(n, 2)+2 if simple else 6):
            g = [lifted(n, m, k, simple) for k in range(min(n, m)+1)]
            law = [plus[y]*sum(minus[k-y]*g[k] for k in range(y, len(g)))
                   for y in range(n+1)]
            assert sum(law) == graph(n, m, simple)
            assert law == enumerate_graphs(n, m, simple), (simple, n, m)


def integral(n, m, simple, steps=512):
    """Direct trapezoidal quadrature of the lift for A=T_0."""
    c = 2*m/n
    terms = []
    exact = F(0)
    for k in range(1, min(n, m)+1):
        j, l = n-k, m-k
        a = F(k**(k-1), fac(k))
        exact += graph(j, l, simple)*a
        d = 1
        if simple:
            d = prod(1-1/j-2*i/(j*j) for i in range(l)) if j else int(l == 0)
        b = (c*j/(2*l))**(2*l) if l else 1
        terms.append((a*d*pairs(l)*b/fac(j), 2*l))
    values = []
    for h in range(steps):
        x = c*cmath.exp(2j*pi*h/steps)
        z = x*cmath.exp(-x)
        total = sum(a*(z*z*cmath.exp((2-2/c)*x))**((2*m-r)//2)
                    for a, r in terms)
        values.append(x**(n-2*m)*total/z**n)
    estimate = sum(values)/steps
    assert abs(estimate/float(exact)-1) < 1e-10


def drift(c):
    return c/2*(1+log(c)-c)-(1-c/2)*log(1-c/2)


def threshold():
    lo, hi = 1.5, 1.99
    for _ in range(48):
        mid = (lo+hi)/2
        if drift(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert 1.82 < lo <= hi < 1.84
    print(f"Threshold near {lo:.12f}")
    for c in [1.5, 1.9]:
        for n in [400, 4000]:
            m = round(c*n/2)
            rate = (lgamma(n+1)-lgamma(n-m+1)+lgamma(m+1)-lgamma(2*m+1)
                    + m*(log(2)+2*log(c)-c)+(m-1)*log(m)-lgamma(m+1))/n
            assert abs(rate-drift(c)) < 2*log(n)/n
            print(f"c={c} n={n} peak rate {rate:.6f} limit {drift(c):.6f}")


def simple_prob(n, m):
    if m > comb(n, 2):
        return 0
    return prod(1-1/n-2*i/(n*n) for i in range(m))


def residual(n, m, simple):
    c = 2*m/n
    logfall = 0.
    out = [1.]
    d = simple_prob(n, m) if simple else 1
    for k in range(1, min(n, m)+1):
        logfall += log1p(-(k-1)/n)+log1p(-(k-1)/m)
        if k == n and k < m:
            out.append(0.)
            break
        value = k*(1+log(c))+logfall
        if m > k:
            value += 2*(m-k)*log1p(-k/n)
        e = simple_prob(n-k, m-k)/d if simple else 1
        out.append(e*exp(value))
    return out


def distances(simple):
    r = 3 if simple else 1
    v = [0.] + [fsum(exp(-j+i*log(j)-lgamma(i+1))/(2*j)
                    for i in range(j-r+1)) for j in range(1, 601)]
    plus, minus = exponentials(v)
    for c in [1.5, 2., 3.]:
        s = c*exp(1-c)
        a = fsum(j*x*s**j for j, x in enumerate(v))
        b = fsum(j*j*x*s**j for j, x in enumerate(v))
        void = exp(-fsum(x*s**j for j, x in enumerate(v)))
        limit = [void*x*s**j for j, x in enumerate(plus)]
        alpha = (3-c-2/c)/2
        beta = (1+2/c)/2 + simple*(1+c)*(1-c/2)
        correction = [p*(alpha*((j-a)**2-b)+beta*(j-a))
                      for j, p in enumerate(limit)]
        goal = fsum(map(abs, correction))/2
        assert goal > 0 and abs(fsum(limit)-1) < 1e-12
        previous = None
        for n in [100, 200, 400]:
            g = residual(n, round(n*c/2), simple)
            law = [plus[y]*fsum(minus[k-y]*g[k] for k in range(y, len(g)))
                   for y in range(len(v))]
            assert abs(fsum(law)-1) < 1e-11
            tv = n*fsum(abs(x-y) for x, y in zip(law, limit))/2
            error = n*fsum(abs(n*(x-y)-z) for x, y, z in
                           zip(law, limit, correction))/2
            print(f"simple={simple} c={c} n={n} n*TV={tv:.7g} "
                  f"limit={goal:.7g} scaled remainder={error:.7g}")
            if previous is not None:
                assert abs(tv-goal) < abs(previous-goal)
            previous = tv


if __name__ == "__main__":
    threshold()
    for model in (False, True):
        exact_checks(model)
        for n, m in [(20, 15), (16, 16), (16, 18)]:
            integral(n, m, model)
        distances(model)
    print("Exact enumeration and numerical diagnostics passed.")
