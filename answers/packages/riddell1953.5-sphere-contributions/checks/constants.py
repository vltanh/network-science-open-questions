"""Exact interval for D and independent quadratures for the first cubic kernels."""

from fractions import Fraction as Q
from math import asin, atan, comb, cos, factorial, fsum, isqrt, log, pi, prod, sin, sqrt


def walk(s):
    """Vp_s(0) from the second derivative of a coordinate convolution."""
    n = 3*s-3
    fact = factorial(n)
    falling = [fact//factorial(n-i) for i in range(s+1)]
    coeffs = [comb(s, k)*(-1)**(s-k) for k in range(s+1)]
    value = 0
    for k in range(s//2+1):
        t = s-2*k
        z = 0
        for c, f in zip(coeffs, falling):
            z = z*t + c*f
        value += comb(s, k) * z * t**(n-s)
        # Replace one (z-1) by (z+1) via synthetic division.
        div = [-coeffs[0]]
        for c in coeffs[1:-1]:
            div.append(div[-1]-c)
        assert div[-1] == coeffs[-1]
        coeffs = [a+b for a, b in zip(div+[0], [0]+div)]
    return -Q(3, 2)**(s-1) * value / fact


def rising(a, n):
    return prod(a+i for i in range(n))


def expansion(k):
    """Return B, the telescoping coefficients and a rational remainder bound."""
    h = [Q(1)]
    for i in range(1, k+1):
        h.append(sum(h[j]*h[i-1-j] for j in range(i))/(i+Q(5, 2)))
        assert h[-1] <= Q(2, 3)**i/2
    b = [Q(1)] + [Q(0)]*k
    power = [Q(1)] + [Q(0)]*k
    for r in range(1, k+1):
        power = [sum(h[j]/(j+1)*power[i-j] for j in range(1, i+1)) for i in range(k+1)]
        for i in range(r, k+1):
            b[i] += (-1)**r * power[i] * rising(Q(3, 2), i+r) / factorial(r)
    assert b[1] == -Q(15, 28)
    lam = []
    for i in range(1, k+1):
        value = Q(comb(2*i, i), 4**i*(i+1)) - b[i] + b[i-1]
        value -= sum(x*rising(j+Q(1, 2), i-j)/factorial(i-j) for j, x in enumerate(lam))
        lam.append(value / (i-Q(1, 2)))
    assert lam[0] == Q(25, 7)
    bound = sum(rising(Q(3, 2), k+1+r)/factorial(r)/2**r for r in range(k+2))
    bound += 2**(k+1)*factorial(k+1)
    bound += abs(b[k]) + 2**(k+2)*(1+sum(map(abs, lam)))
    return b, lam, bound


def root_bounds(x):
    scale = 10**36
    r = isqrt(x.numerator * scale**2 // x.denominator)
    return Q(r, scale), Q(r+1, scale)


def atan_bounds(t):
    z = sum(Q((-1)**i, t**(2*i+1)*(2*i+1)) for i in range(36))
    return z, z + Q(1, 73*t**73)


def certified_d(m, k):
    a, b = atan_bounds(5)
    u, v = atan_bounds(239)
    cmin = root_bounds(Q(250, 9)/(16*b-4*u))[0]
    cmax = root_bounds(Q(250, 9)/(16*a-4*v))[1]
    assert 1 < cmin <= cmax < 3
    assert m >= 16 and isqrt(m)**2 == m
    b, lam, bound = expansion(k)
    r = isqrt(m)
    value = sum((s-1)*walk(s) for s in range(3, m+1))
    coeff = 2*r + sum(x/m**i for i, x in enumerate(lam)) / r
    assert coeff > 0
    err = cmax*bound / ((k+Q(1, 2))*r*m**k)
    return value - cmax*coeff - err, value - cmin*coeff + err


def quad(f, a, b, n=4096):
    h = (b-a)/n
    return h/3*(f(a)+f(b)+fsum((4 if i % 2 else 2)*f(a+h*i) for i in range(1, n)))


def log_bounds(x):
    """atanh series for 1 <= x <= 2."""
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    v = sum(2*t**(2*i+1)/(2*i+1) for i in range(36))
    return v, v + 2*t**73/(73*(1-t*t))


def certified_a2():
    a, b = atan_bounds(5)
    u, v = atan_bounds(239)
    p, q = 16*a-4*v, 16*b-4*u
    cmin = root_bounds(Q(250, 9)/q)[0]
    cmax = root_bounds(Q(250, 9)/p)[1]
    l, r = log_bounds(Q(4, 3))
    li = sum(Q((-1)**i, 3**i * i**2) for i in range(1, 73))
    u0 = p*p/3 + 4*(li-Q(1, 3**73 * 73**2))-16*r/3
    u1 = q*q/3 + 4*li-16*l/3

    def integral(x2, log2x):
        return sum(Q(comb(2*j, j), 4**j*(2*j+1))*x2**j*(log2x-Q(1, 2*j+1))
                   for j in range(64))

    # T = 8 sqrt(2) times (primitive at 1/3 minus primitive at 4 sqrt(2)/9).
    l1, r1 = log_bounds(Q(3, 2))
    l2, r2 = log_bounds(Q(128, 81))
    s0, s1 = root_bounds(Q(2))
    err = 20*Q(2, 5)**64
    t0 = 8*s1/3*integral(Q(1, 9), -r1) - Q(64, 9)*integral(Q(32, 81), r2/2) - err
    t1 = 8*s0/3*integral(Q(1, 9), -l1) - Q(64, 9)*integral(Q(32, 81), l2/2) + err
    assert 0 < t0 < t1 and 0 < u0 < u1
    return Q(500, 9)*cmin*(t0/24+u0/16), Q(500, 9)*cmax*(t1/24+u1/16)


def cubic_constants():
    beta = asin(1/3)
    tetra = -2**2.5 * quad(lambda x: log(2*sin(x/2)), 2*beta, 4*beta)

    def rajantie(x):
        # D. J. Broadhurst, arXiv:hep-th/9805025, equation (33).
        numerator = (log(3/4)+log((3+x)/(2+x))
                     - x*x/(4-x*x)*log(4/(2+x))
                     + x/(2+x)*log((3+x)/3))
        return numerator/sqrt(3-x*x)

    assert abs(tetra - 2**2.5*quad(rajantie, 0, 1)) < 1e-12
    dilog = fsum((-1/3)**k / k**2 for k in range(1, 80))
    doubled = pi*pi/3 + 4*dilog - 16/3*log(4/3)
    direct = quad(lambda x: atan(sin(x)/(2*cos(x)))**2 * cos(x)**2, 0, pi/2)
    assert abs(doubled - 16/pi*direct) < 1e-12
    c = 5/3*sqrt(10/pi)
    a1 = c*c*2*pi/12
    a2 = c**3*2*pi*(tetra/24+doubled/16)
    assert abs(a1-125/27) < 1e-12 and abs(a2-6.56001149622345) < 1e-12
    return a2


if __name__ == "__main__":
    assert walk(2) == 1 and walk(3) == Q(15, 32) and walk(4) == Q(34, 105)
    lo, hi = certified_d(144, 13)
    assert Q("-14.8922350806755") < lo < hi < Q("-14.8922350806753")
    print("Certified endpoints rounded for display", f"{float(lo):.15f}", f"{float(hi):.15f}")
    lo, hi = certified_a2()
    assert Q("6.5600114962234") < lo < hi < Q("6.5600114962235")
    print("Excess two by quadrature", f"{cubic_constants():.12f}")
