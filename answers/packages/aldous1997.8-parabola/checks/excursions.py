"""Diagnostics for the excursion-height formula. The outputs use approximate arithmetic."""

from decimal import Decimal as D, getcontext
from fractions import Fraction
from math import comb, exp, factorial, fsum, pi, sqrt

getcontext().prec = 80
PI = D("3.141592653589793238462643383279502884197169399375105820974944592307816406286209")


def coefficients(degree):
    """Power series for the area moment generating function."""
    K, scale = [-D(1) / 2], [D(-2), 2 * (2 * PI).sqrt()]
    for k in range(1, degree + 1):
        K.append((3*k-4) * K[-1] / 4 + sum(K[i]*K[k-i] for i in range(1, k)))
        if k >= 2:
            u = D(3*k-7) / 2
            scale.append(scale[k-2] / (2*u*(u+1)*(u+2)))
    return [K[i]*scale[i] for i in range(degree+1)]


def endpoint(lam):
    """Unit-slope solution and derivative at height one."""
    prev, a, b = D(0), D(0), D(1)
    value, slope = b, b
    for k in range(2, 295):
        prev, a, b = a, b, 2 * (lam*a-prev) / (k*(k-1))
        value += b
        slope += k*b
    return value, slope


def eigen(n):
    base = -(n*PI)**2 / 2
    before, lam = base, base + D("0.5")
    last = endpoint(before)[0]
    for _ in range(20):
        value, slope = endpoint(lam)
        if abs(value) < D("1e-46"):
            break
        before, lam, last = lam, lam-value*(lam-before)/(value-last), value
    else:
        raise ArithmeticError(n)
    assert base < lam < base + 1 and slope*slope > 1
    return lam, 2 / (slope*slope - 1)


def weight(x, coeff, modes):
    z = x*x.sqrt()
    full = D(0)
    for c in reversed(coeff):
        full = c + z*full
    capped = (PI/2).sqrt() * z * sum(w * (x*v).exp() for v, w in modes)
    assert 0 < capped < full
    return float((full-capped) / ((2*PI).sqrt()*x*z))


def F(t, x):
    return ((x-t)**3+t**3)/6


def example(unit, values, drift):
    """Midpoint convolution at h=1. Omit total lengths above 8."""
    limit = 8*unit
    weights = [w/unit for w in values]
    one = len(weights)
    # Index i in the jth power has length j/25 + (i+j/2)/unit.
    power = [1.]
    terms = [1.]
    for j in range(1, 10):
        nxt = [0.] * min(limit, len(power)+one-1)
        for i, a in enumerate(power):
            if a:
                for k in range(min(one, len(nxt)-i)):
                    nxt[i+k] += a*weights[k]
        power = nxt
        terms.append(fsum(w * exp(-F(drift, s)) for i, w in enumerate(power)
                          if (s := j/25 + (i+j/2)/unit) <= 8) / factorial(j))
    assert terms[-1] < 1e-12
    return fsum(terms[::2])-fsum(terms[1::2])


def main():
    for n in range(1, 38):
        for k in range(40):
            assert sum((-1)**j*comb(n,j) for j in range(k+1)) == (-1)**k*comb(n-1,k)
    for i in range(-9, 10):
        for j in range(61):
            t, s = Fraction(i, 3), Fraction(j, 2)
            assert F(t, s) >= 19*s**3/120 - 800*max(t, 0)**3/3
            assert F(t, s+1) == F(t, s)+F(t-s, 1)
    coeff = coefficients(164)
    assert abs(float(coeff[1])-sqrt(pi/8)) < 1e-15
    assert abs(float(coeff[2])-5/24) < 1e-15
    modes = [eigen(i) for i in range(1, 17)]
    last = None
    for unit in (25, 50, 100):
        values = [weight(D("0.04") + (D(i)+D("0.5"))/unit, coeff, modes)
                  for i in range(6*unit)]
        row = [example(unit, values, t) for t in (-1, 0, 1)]
        print("step", 1/unit, "h=1, t=-1,0,1", *(f"{v:.9f}" for v in row))
        assert 1 > row[0] > row[1] > row[2] > 0
        if last:
            assert max(abs(x-y) for x,y in zip(last,row)) < 1e-5
        last = row


if __name__ == "__main__":
    main()
