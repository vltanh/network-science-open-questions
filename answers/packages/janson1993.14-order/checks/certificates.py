"""Polynomial sign certificates over the rationals for the top-line comparison."""
from math import factorial
import sympy as sp

x, y, z = sp.symbols("x y z")


def positive(name, expr):
    """Check the sign throughout the closed nonnegative orthant."""
    num, den = sp.fraction(sp.cancel(sp.together(expr)))
    for part in (num, den):
        poly = sp.Poly(part, x, y, z, domain=sp.QQ)
        if poly.TC() <= 0 or min(poly.coeffs()) < 0:
            raise ArithmeticError((name, poly))
    print(name, "positive")


def bidiagonal(k, v, odd):
    q = 2*k+v+2*odd
    den = k+1+2*v if odd else sp.prod(q+j for j in range(1, 5))
    return v*(k+1-v)/den, v**2*(k+2*v-1+odd)/(2*q*den)


def discriminants():
    i = 2+x
    k = i+y
    for odd in (0, 1):
        a, b = bidiagonal(k, i-1, odd)
        c, d = bidiagonal(k, i, odd)
        f, g = bidiagonal(k, i+1, odd)
        xx, yy, zz = c*c-a*f, 2*c*d-a*g-b*f, d*d-b*g
        positive(f"X at parity {odd}", xx)
        positive(f"4XZ-Y^2 at parity {odd}", 4*xx*zz-yy**2)


def target(i, d):
    return 6*(d+1)*(2*d+3*i)/(i*(d+3*i-1))


def bound(i, l):
    return l/(i-1)+3*l/(l+4*(i-2))


def convolution():
    i = 3+x
    d = 5*(i-2)+1+y
    low = sum(sp.Rational(6, factorial(j+3)) *
              sp.prod(bound(i, d+1-h) for h in range(j+1)) for j in range(5))
    positive("convolution", low-target(i, d))
    d = 2+y
    low = (d+4)*(1+(d+3)/4+(d+3)*(d+2)/20)
    positive("convolution at i=2", low-target(2, d))


def diagonal(k, i, t):
    a = 8*(k-i+1)*(2*k+i)/3
    b = 2*((i-1)*(k+2*i+1)+i*(k+2*i-1))
    c = (k+2*i-3)*(k+2*i+1)
    u = 3*(i-1)**2*t/(2*(k-i+2)*(2*k+i-1))
    return 2+5*u, a+(b+c*u)*t


def compare(name, i, d, t):
    k = i+d
    n, q = diagonal(k, i, t)
    m, r = diagonal(k, i+1, t)
    positive(name, m*q-n*r)


def losses():
    i = 2+x
    compare("d=0", i, 0, 1/(1+z))
    compare("d up to 5(i-2)", i, 5*x/(1+y), 1/(1+z))
    compare("t up to 2/3", i, y, 2/(3*(1+z)))


if __name__ == "__main__":
    discriminants()
    convolution()
    losses()
