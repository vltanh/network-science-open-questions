"""Exact comparisons and direct simulations of column correlation."""

from fractions import Fraction as Q
from itertools import product
from math import isclose, sqrt


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def centered_dot(x, y):
    return len(x)*dot(x, y) - sum(x)*sum(y)


def pearson(matrix):
    columns = list(zip(*matrix, strict=True))
    norms = [sqrt(centered_dot(x, x)) for x in columns]
    if min(norms) == 0:
        raise ValueError("constant column")
    return [[centered_dot(x, y) / (u*v) for y, v in zip(columns, norms)]
            for x, u in zip(columns, norms)]


def square(matrix):
    return [[dot(x, y) for y in matrix] for x in matrix]


def energy(matrix):
    return sum(dot(row, row) for row in matrix)


def near(x, y):
    return isclose(x, y, abs_tol=1e-11, rel_tol=1e-11)


def paired_trajectory():
    # The added columns have varying means and opposite standardized directions.
    data = [[-2, -1, -2, 0], [3, 0, -2, 0], [0, -1, -3, 1],
            [3, 0, -2, -3], [3, 3, -1, 1], [0, 3, -1, 2]]
    matrix = pearson([row + [j-2*x for j, x in enumerate(row)] for row in data])
    n = len(matrix)
    for t in range(10):
        assert all(near(row[j], -row[j+4]) for row in matrix for j in range(4))
        signs = [1 if x >= 0 else -1 for x in matrix[0]]
        margin = min(x*a*b for row, a in zip(matrix, signs)
                     for x, b in zip(row, signs))
        if t <= 2:
            assert margin < -0.4
        if t == 3:
            assert 0.14 < margin < 0.15
        if t == 9:
            assert margin > 1-1e-11
        nxt = pearson(matrix)
        power = square(matrix)
        m = [row[i] for i, row in enumerate(power)]
        v = [dot(u, w)-a*a for u, w, a in zip(matrix, power, m)]
        assert min(v) > -1e-10
        assert energy(nxt)-energy(matrix) >= 2*sum(v)/n-1e-9
        for i, j in product(range(n), repeat=2):
            assert near(nxt[i][j], power[i][j]/sqrt(m[i]*m[j]))
            assert (nxt[i][j]-matrix[i][j])**2 <= sum(v)+1e-9
            if margin > 0:
                assert signs[i]*signs[j]*nxt[i][j] >= 2*margin/(1+margin**2)-1e-11
        matrix = nxt


def exceptional_inputs():
    for raw in ([[0, 1], [0, 2]], [[1]*4]*4):
        try:
            pearson(raw)
        except ValueError:
            continue
        raise AssertionError("expected an undefined Pearson correlation")
    axes = [[a*b*(i == j) for j, b in product(range(5), (-1, 1))]
            for i, a in product(range(5), (-1, 1))]
    assert all(near(x, y) for u, v in zip(axes, pearson(axes)) for x, y in zip(u, v))
    # Positive equicorrelation can lose energy at the first centering.
    matrix = [[1 if i == j else 0.8 for i in range(5)] for j in range(5)]
    simplex = pearson(matrix)
    assert energy(simplex) < energy(matrix)
    assert all(near(simplex[i][j], 1 if i == j else -0.25)
               for i, j in product(range(5), repeat=2))
    assert all(near(x, y) for u, v in zip(simplex, pearson(simplex)) for x, y in zip(u, v))


def envelope(d):
    return (2*d/(1+d*d), (7*d*d+10*d-1)/(11*d*d+2*d+3))


def witnesses(d):
    signs = (1, 1, -1, -1)
    flip = (1, -1, -1, 1)
    paired = [[((1+d)*a*b+(1-d)*u*v)/2 for b, v in zip(signs, flip)]
              for a, u in zip(signs, flip)]
    shifted = [[d*a*b+(1-d)*(i == j) for j, b in enumerate(signs)]
               for i, a in enumerate(signs)]
    for matrix, target in zip((paired, shifted), envelope(d)):
        a, b = matrix[:2]
        assert centered_dot(a, a) == centered_dot(b, b) > 0
        assert centered_dot(a, b)/centered_dot(a, a) == target
        if 7*d*d+10*d >= 1:
            assert target >= 0
    if 11*d*d+6*d < 1:
        assert envelope(d)[1] < d


def projected_boxes(d, n):
    # Integer coordinates with a shared denominator test the unnormalized inequality.
    a, b = d.numerator, d.denominator
    levels = (2*a, a+b, 2*b) if n == 4 else (a, b)
    signs = (1,)*(n//2) + (-1,)*(n//2)
    rows = [tuple(s*x for s, x in zip(signs, p)) for p in product(levels, repeat=n)]
    norms = [centered_dot(x, x) for x in rows]
    r = min(envelope(d))
    assert min(norms) > 0 and r >= 0
    for (x, u), (y, v) in product(zip(rows, norms), repeat=2):
        assert 2*r.denominator*centered_dot(x, y) >= r.numerator*(u+v)


def boundary():
    lo = Q(13383054, 10**8)
    hi = lo + Q(1, 10**8)
    assert 11*lo**2+6*lo < 1 < 11*hi**2+6*hi
    for d in (Q(1, 100), Q(1, 10), lo, hi, Q(1, 6), Q(1, 4), Q(1, 2), Q(99, 100), Q(1)):
        witnesses(d)
        if 7*d*d+10*d >= 1:
            projected_boxes(d, 4)
            projected_boxes(d, 6)
    root = (2*sqrt(5)-3)/11
    signs = (1, 1, -1, -1)
    shifted = [[root*a*b+(1-root)*(i == j) for j, b in enumerate(signs)]
               for i, a in enumerate(signs)]
    step = pearson(shifted)
    assert near(step[0][1], root)
    nxt = pearson(step)
    assert min(a*b*nxt[i][j] for i, a in enumerate(signs)
               for j, b in enumerate(signs)) > root


if __name__ == "__main__":
    paired_trajectory()
    exceptional_inputs()
    boundary()
    print("Projected boxes, extremizers, orbit bounds and exceptional inputs passed.")
