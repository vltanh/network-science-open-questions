"""Exact mark coefficients and numerical diagnostics for the contour formula."""

import cmath
from fractions import Fraction as Q
from math import factorial, fsum, gamma, isclose, pi, sqrt


def coefficients(n):
    """R is the Riccati series. c and e encode connected and arbitrary profiles."""
    R = [Q(-1)]
    for k in range(1, n+2):
        R.append((sum(R[i]*R[k-i] for i in range(1,k)) + (3*k-4)*R[k-1])/2)
    c = [Q(0)] + [R[r+1]/(3*r) for r in range(1,n+1)]
    assert c[1] == Q(5,24)
    e = [Q(1)]
    for r in range(1,n+1):
        e.append(sum(i*c[i]*e[r-i] for i in range(1,r+1))/r)
        assert e[r] == e[r-1]*Q((6*r-5)*(6*r-1),24*r)
        ratio = Q((6*r+1)*(6*r+5),24*(r+1))
        ratio *= Q((6*r+7)*(6*r+11),24*(r+2))
        ratio *= Q(4,3*(3*r+2)*(3*r+4))
        assert ratio <= Q(1,3)
    for r in range(n+1):
        u = Q(1)
        for i in range(r):
            u *= (i+Q(1,2))
        assert c[1]**r/(factorial(r)*3**r*u) == Q(5,18)**r/factorial(2*r)
    return e


def contour(y, t, steps):
    """Symmetric trapezoid rule on a vertical contour for the scaled integral."""
    d = max(1., -t, y**(1/3))
    def ordinate(j):
        z = d+1j*j/steps
        return (z**(1-y)*cmath.exp(z**3/3+t*z*z/2-t**3/6)).real
    return (ordinate(0)+2*fsum(ordinate(j) for j in range(1,12*steps+1))) / (
        steps*sqrt(2*pi))


def check():
    e = coefficients(80)
    for t in (-1., 0., 1.):
        for steps in (16,32):
            a = [contour(3*r+.5, t, steps) for r in range(len(e))]
            assert min(a) > 0
            total = fsum(float(v)*x for v,x in zip(e,a))
            assert isclose(total, 1., abs_tol=1e-10, rel_tol=0)
            if t == 0:
                for r in range(16):
                    ref = sqrt(2*pi)/(3**(r+.5)*gamma(r+.5))
                    assert isclose(a[r],ref,rel_tol=1e-11)
                assert isclose(a[0],sqrt(2/3),rel_tol=1e-12)
            print(f"t={t:+.0f} step=1/{steps} void={a[0]:.12f} total={total:.12f}")


if __name__ == "__main__":
    check()
