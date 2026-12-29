"""Exact digit covariance recursions and limiting variance at b-adic phases."""

from fractions import Fraction as Q
from functools import cache
from math import log


def covariance(b, ell, fixed):
    """Average over the origin digit before recursing on the parent positions."""
    a = [Q(i < ell) if fixed else Q(ell, b) for i in range(b)]

    @cache
    def r(h):
        if h == 0:
            return Q(1)
        self_weight, others = Q(0), Q(0)
        for i in range(b):
            k, j = divmod(i+h, b)
            w = a[i]*a[j]/b
            if k == h:
                self_weight += w
            else:
                assert k < h
                others += w*r(k)
        return others/(1-self_weight)

    return r


def digit_gap(b, ell, fixed):
    """Return E D and x -> E (x-D)_+ for x on the b-adic grid."""
    if not fixed:
        return Q(1, 3), lambda x: x*x-x**3/3 if x < 1 else x-Q(1, 3)
    mean = Q(ell**2-1, 3*(b*ell-1))
    diameter = Q(ell-1, b-1)

    @cache
    def distance(x):
        # For symmetric Z, E|Z-x| equals E max(|Z|,|x|).
        if x == 0:
            return mean
        if x >= diameter:
            return x
        return sum((ell-abs(i))*distance(abs(b*x-i))
                   for i in range(1-ell, ell))/(ell**2*b)

    return mean, lambda x: distance(x)-mean


def profile(b, ell, fixed, t):
    """Exact sum over scales, using geometric series at both ends."""
    assert t >= 1
    rho = Q(ell, b)
    a = (1-rho) if fixed else (1-rho**2)
    mean, gap = digit_gap(b, ell, fixed)
    result = t/(1-Q(b, ell**2))-mean/(1-Q(1, ell**2))
    k = 1
    while t/b**k > 1:
        result += ell**(2*k)*gap(t/b**k)
        k += 1
    if fixed:
        # Below this cutoff only identical first digits can contribute.
        while t/b**k > 1-Q(ell-1, b-1):
            result += ell**(2*k)*gap(t/b**k)
            k += 1
        result += ell**(2*k)*gap(t/b**k)/(1-rho)
    else:
        u = t/b**k
        result += ell**(2*k)*(u*u/(1-rho**2)-u**3/(3*(1-rho**2/b)))
    return a*result


def run(b, ell, fixed, depth):
    r = covariance(b, ell, fixed)
    h = log(ell)/log(b)
    assert Q(1, 2) < h < 1
    rho = Q(ell, b)
    a = (1-rho) if fixed else (1-rho**2)
    mean, _ = digit_gap(b, ell, fixed)
    for t in sorted({Q(1), Q(b+1, b), Q(2*b-1, b)}):
        v = profile(b, ell, fixed, t)
        assert profile(b, ell, fixed, b*t) == ell**2*v
        errors = []
        for m in range(1, depth+1):
            n = t*b**m
            assert n.denominator == 1
            n = int(n)
            var = n+2*sum((n-j)*r(j) for j in range(1, n))
            assert 0 < var <= n**2
            correction = a*b*n/(ell**2-b)-mean*(1-r(n)+a/(ell**2-1))
            assert var+correction == ell**(2*m)*v
            errors.append(abs(var/ell**(2*m)-v))
        assert errors[-1] < errors[0]
        print("D" if fixed else "R", b, ell, "phase", t,
              "normalized profile", round(float(v)/float(t)**(2*h), 9),
              "variance discrepancy at depth", depth, round(float(errors[-1]), 9))


if __name__ == "__main__":
    for model in [True, False]:
        run(3, 2, model, 8)
        run(4, 3, model, 6)
        run(5, 3, model, 5)
    run(2, Q(3, 2), False, 11)
    print("Exact variance scaling and finite covariance checks passed.")
