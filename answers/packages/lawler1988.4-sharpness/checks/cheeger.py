#!/usr/bin/env python3
"""Exact cut, variational and regular graph checks for the finite Cheeger examples."""

from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def cuts(m, edges, kill=None):
    """Enumerate every admissible set including the whole killed domain."""
    best = None
    full = sum(m)
    for bits in product((0, 1), repeat=len(m)):
        vol = sum(a * b for a, b in zip(bits, m))
        if not vol or kill is None and vol == full:
            continue
        flow = sum(w for i, j, w in edges if bits[i] != bits[j])
        if kill is None:
            vol = min(vol, full - vol)
        else:
            flow += sum(z * k for z, k in zip(bits, kill))
        h = F(flow, vol)
        best = h if best is None else min(h, best)
    return best


def quadratic(m, edges, kill, f):
    energy = sum(w * (f[i] - f[j])**2 for i, j, w in edges)
    energy += sum(k * u**2 for k, u in zip(kill, f))
    return energy / sum(w * u**2 for w, u in zip(m, f))


def positive(m, edges, kill, lower, gap=False):
    """Exact positive pivots for the energy minus a multiple of squared norm."""
    H = [[F(0) for _ in m] for _ in m]
    for i, w in enumerate(m):
        H[i][i] = kill[i] - lower * w
    for i, j, w in edges:
        H[i][i] += w
        H[j][j] += w
        H[i][j] -= w
        H[j][i] -= w
    if gap:
        # Eliminate the center using the mean-zero constraint.
        t = range(len(m) - 1)
        ratios = [w / m[-1] for w in m[:-1]]
        H = [[H[i][j] - H[-1][j] * ratios[i] - H[i][-1] * ratios[j]
              + H[-1][-1] * ratios[i] * ratios[j] for j in t] for i in t]
    for i, row in enumerate(H):
        assert row[i] > 0
        for j in range(i + 1, len(H)):
            q = H[j][i] / row[i]
            for k in range(i + 1, len(H)):
                H[j][k] -= q * row[k]


def path(r, N):
    p = 1 / (1 + r*r)
    u = 2*p - 1
    b = p*(1-r)**2
    n = N + 1
    m = [1 / (1-r*r)] + [r**(-2*i) for i in range(1, n)]
    c = [p*r**(-2*i) for i in range(n)]
    edges = [(i, i+1, c[i]) for i in range(N)]
    kill = [F(0)] * N + [c[N]]
    f = [r**i for i in range(n)]
    assert cuts(m, edges, kill) == u
    assert (1-b)**2 + u*u == 1
    R = quadratic(m, edges, kill, f)
    assert R == (N*b + p) / (N + m[0])
    assert b < R <= b + F(1, n)
    positive(m, edges, kill, b)
    if r == F(1, 3):
        for alpha in (F(1, 4), F(3, 4), F(19, 20)):
            scaled = [(i, j, alpha*w) for i, j, w in edges]
            loss = [alpha*z + 2*(1-alpha)*v for z, v in zip(kill, m)]
            h = cuts(m, scaled, loss)
            assert h == alpha*u + 2*(1-alpha)
            assert quadratic(m, scaled, loss, f) == alpha*R + 2*(1-alpha)
            positive(m, scaled, loss, (4*h-2)/3)
    center = 2*n
    links = [(s+i, s+j, w) for s in (0, n) for i, j, w in edges]
    links += [(N, center, c[N]), (N+n, center, c[N])]
    masses = m + m + [2*sum(m)]
    trial = f + [-x for x in f] + [0]
    zero = [F(0)] * len(masses)
    assert cuts(masses, links) == u
    assert not sum(x*y for x, y in zip(masses, trial))
    assert quadratic(masses, links, zero, trial) == R
    positive(masses, links, zero, b, gap=True)


def equality():
    for a in (F(0), F(1, 7), F(1, 2), F(1)):
        m = [F(1), F(3)]
        kill = [2-2*a, 6-2*a]
        edges = [(0, 1, a)]
        h = cuts(m, edges, kill)
        assert h == 2-a
        assert quadratic(m, edges, kill, [3, 1]) == (4*h-2)/3


def lines(ell, k):
    """Check the cut inequality on every subset of a small affine plane."""
    vertices = list(product(range(ell), repeat=2))
    edges = [(i, j) for i, j in combinations(range(len(vertices)), 2)
             if any((vertices[i][1] - vertices[j][1]
                     - slope*(vertices[i][0] - vertices[j][0])) % ell == 0
                    for slope in range(k))]
    assert len(edges)*2 == ell**2 * k*(ell-1)
    for bits in product((0, 1), repeat=len(vertices)):
        H = sum(bits)
        crossing = sum(bits[i] != bits[j] for i, j in edges)
        assert crossing*ell >= (k-1)*H*(ell**2-H)


def regular(a, b, N):
    """Verify degrees and sizes symbolically without allocating the whole graph."""
    d, x = a+b, a-b
    assert 0 < 2*x < d
    A, t = a**(N+1), 8*d
    ell = t*t*d*A + 1
    while any(ell % i == 0 for i in range(3, isqrt(ell)+1, 2)):
        ell += 2
    D = t*ell
    P, Q = D*a//d, D*b//d
    sizes = [D*d*a*b**N] + [D*d*x*a**i*b**(N-i) for i in range(1, N+1)]
    assert sizes[0] > 2*Q and P+Q == D
    for i in range(N):
        left = P if i else P-Q
        assert sizes[i]*left == sizes[i+1]*Q
        assert left <= sizes[i+1] and Q <= sizes[i]
    C = 2*t*t*x*A
    assert 2*sizes[N]*P == ell*ell*C and P <= ell*ell
    extra = D-C-(t-1)*(ell-1)
    assert extra % 2 == 0 and 0 <= extra <= ell**2-1-(t-1)*(ell-1)
    W = 2*sum(sizes)
    assert W == 2*D*d*A and W*t <= 2*ell**2
    assert (P-Q+C)*2*t <= (t-2)**2*ell
    assert sizes[N]*P == (P-Q)*sum(sizes)
    Z = D*d*x*b**N
    for i, mass in enumerate(sizes):
        scale = F(a, b)**i
        assert mass == Z * (scale if i else F(a, x))
        outgoing = P if i else P-Q
        assert F(mass * outgoing, D) == Z * scale * F(a, d)


def main():
    equality()
    for r, N in product((F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(9, 10)), (1, 2, 4)):
        path(r, N)
    for k in range(1, 4):
        lines(3, k)
    for a, b in ((2, 1), (3, 2), (5, 2), (8, 3)):
        for N in (1, 3):
            regular(a, b, N)
    for k in (4, 5, 10, 100, 1000):
        u = F(2*k+1, 2*k*k+2*k+1)
        p = (1+u)/2
        r = F(k, k+1)
        R = (k**4*p*(1-r)**2 + p)/(k**4 + 1/(1-r*r))
        assert 1 < 2*R/u**2 <= 1 + F(3, k*k)
    print("Cut minima, Rayleigh bounds and regular graph parameters agree.")


if __name__ == "__main__":
    main()
