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


low_radius()
high_degree()
envelope()
print("Finite Perron comparisons passed.")
