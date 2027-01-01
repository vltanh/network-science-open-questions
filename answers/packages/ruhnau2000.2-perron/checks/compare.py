"""Exact arithmetic for the finite comparisons. Run with assertions enabled."""

from fractions import Fraction as Q
from functools import cache

if not __debug__:
    raise RuntimeError("Run without -O")


@cache
def path(m, x):
    """First weight, total, profile and its derivative."""
    r = h = dr = dh = Q(0)
    for _ in range(m):
        r = 1 / (x - r)
        dr = (dr - 1) * r**2
        dh = dr * (1 + h) + r * dh
        h = r * (1 + h)
    return r, h, 1 + x + h - r, 1 + dh - dr


def F(m, x):
    return path(m, x)[2]


def sign(d, m, x):
    return x - (d - 1) / x - path(m, x)[0]


b = Q(5, 2)
c = Q("2.4975")
assert sign(6, 2, Q("2.48")) < 0
assert 1 + Q("2.48") + 1/(b*b-1) > Q("3.646")
assert Q("2.646")**2 > 7
assert sign(6, 3, c) > 0 and F(3, c) < Q("3.828")
assert Q("2.828")**2 < 8


def tangent(i, j, a):
    """Value and slope at a of 1+x+r_i(x) h_j(x)."""
    r = h = dr = dh = Q(0)
    for k in range(1, max(i, j)+1):
        r = 1 / (a-r)
        dr = (dr-1)*r**2
        dh = dr*(1+h) + r*dh
        h = r*(1+h)
        if k == i:
            u, du = r, dr
        if k == j:
            v, dv = h, dh
    return 1+a+u*v, 1+du*v+u*dv


def low_radius():
    a = Q(9, 4)
    assert a*a > 5
    for j, bound, d in [(1, "3.31", 5), (2, "3.6", 6), (3, "3.83", 8), (5, "4", None)]:
        value, slope = tangent(2, j, a)
        assert min(value, value+(2-a)*slope) > Q(bound)
        if d is not None:
            assert (Q(bound)-1)**2 > d
    a = Q(223, 100)
    assert a*a < 5
    for j, bound in [(2, "3.45"), (3, "3.646")]:
        value, slope = tangent(j, j-1, a)
        assert slope > 0 and value > Q(bound)
        assert (Q(bound)-1)**2 > j+4


def high_degree():
    for d, x in [(7, Q("2.676")), (8, Q("2.85"))]:
        assert sign(d, 2, x) < 0
        for n in range(d+2, 12):
            assert F(n-d, x) > F(n-6, b)
        assert F(12-d, x) > 4


def envelope():
    u = Q(1, 4)
    assert 75*u + 24*u**2 + 3*u**3 < 21
    assert 7-64*u+279*u**2-525*u**3 == Q(15, 64)
    assert Q(459, 4)**2 < 4*525*Q(367, 16)
    assert (3+u)*(1+u)**2/(16*(1-u))*Q(5, 8)**3 < Q(1, 9)
    v = Q(1, 9)
    assert (3+v)*(1+v)**2/(16*(1-v)) == Q(175, 648)
    assert 6*Q(175, 648)*Q(5, 9)**3 < Q(1, 3)
    assert (3+v)/(4*(1-v)) == Q(7, 8)
    assert 4-27*Q(1, 8) > 0


def fork_bounds():
    low, high = Q("2.499"), Q("2.501")
    assert Q("0.399")*high < 1
    assert Q("0.47")*(high-Q(".399")) < 1
    assert 1 + path(2, Q(2))[0]*path(10, Q(2))[1] > Q("4.001")
    for left, right in [(Q(2), Q(11, 5)), (Q(11, 5), Q(9, 4))]:
        assert 1+left+path(2, right)[0]*path(10, right)[1] > Q("4.001")
    assert path(5, high)[1] > Q(".95")
    assert Q(".502")/Q(".95") < Q(".53")
    assert 1/(high**2-1) > Q(".189")
    assert 1/(high**2-2) > Q(".233")
    assert Q(".233")*(1+Q(".399")) + Q(".189") > Q(".502")
    assert Q(".399")*(1+Q(".233")) > Q(".49")
    assert 2/(high-1) > Q("1.33") and 2/(low-1) < Q("1.34")
    assert high**2 - 2 < low + 2
    assert (high-1)*Q(".51") < Q(".77")
    gap = (low-2)*Q("1.798")+1-Q("1.703")-Q(".77")*(1-Q(".49")*Q("1.703"))
    assert gap > (high-2)/16
    for extra, floor in [(".798", Q(3, 8)), (".869", Q(9, 16))]:
        assert (low-1)*Q(extra) - 1 - Q(".001") > (high-2)*floor
    assert 16*(Q(128, 2**64)+4*Q(2, 3)**48) < Q(".001")**2
    assert Q(128, 2**64) < Q(".399")**12/16


def terminal_formula(m, q):
    """Evaluate a forked arm independently by following its path toward the root."""
    x = q + 1/q
    r = 1/(x-2/x)
    h = (1+2/x)*r
    y = r
    for _ in range(m-1):
        r = 1/(x-r)
        h = (1+h)*r
        y *= r
    assert y == (1+q*q)*q**m / (1+q**(2*m+2))
    assert (x-2)*h + r - 1 == (x-2)*y/x
    assert r-q == q**(m-1)*(1-q*(x-2/x))*y


fork_bounds()
for length in (2, 3, 12, 56, 100):
    for parameter in (Q(1, 3), Q(49, 100), Q(1, 2), Q(51, 100)):
        terminal_formula(length, parameter)
low_radius()
high_degree()
envelope()
print("Finite Perron comparisons passed.")
