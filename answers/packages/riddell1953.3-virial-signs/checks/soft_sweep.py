"""Radial convolution enclosures for inverse powers. Use python-flint 0.9.0."""

from functools import lru_cache
from itertools import pairwise
from math import comb

from flint import arb, arb_poly, arb_series, ctx

ctx.prec = 100
z, o = arb(0), arb(1)


def coeff(f, i, e):
    """Quadratic Bernstein enclosure with middle coefficient error e."""
    a, b = f[i : i + 2]
    return (a, (a + b) / 2 + arb(0, e), b)


def restrict(f, side):
    return [x.lower() if side < 0 else x.upper() for x in f]


def extreme(f, side):
    v = restrict(f, side)
    if side < 0 and any(t < 0 for t in v):
        return [z, z, z]
    return v


def profile(x, k):
    """g and its derivative in the exponent."""
    if x == 0:
        return o, z
    t = x.log()
    # On each side of x=1 the functions exp(-u) and u*exp(-u)
    # are monotone in u=x^(-k).
    u, v = (-k * t).lower().exp(), (-k * t).upper().exp()
    if u > 100:
        return o + arb(0, "1e-35"), arb(0, "1e-35")
    a, b = (-u).exp(), (-v).exp()
    y = (u * a).union(v * b)
    if not (v < 1 or u > 1):
        y = y.union((-o).exp())
    return (1 - a).union(1 - b), -t * y


def radial_error(left, r, k, h):
    """Enclose h²/4 times the radial second derivatives of F, g, H and dg."""
    if r <= o / 4:
        # With u >= 64, 4096*u^5*exp(-u) bounds every derivative here.
        return [arb("1e-10") * h * h] * 4
    # The quadratic coefficients are half the second derivatives throughout the cell.
    x = arb_series([left.union(r), o], 3)
    log_x = x.log()
    u = (-k * log_x).exp()
    decay = (-u).exp()
    g = 1 - decay
    dg = -log_x * u * decay
    return [(abs(v[2]) * h * h / 2).upper() for v in (x * g, g, x * dg, dg)]


def data(N, m, L, k, mode):
    h = o / N
    Q = m + L
    knots = [i * h for i in range(Q + 1)]
    g, dg = zip(*(profile(x, k) for x in knots))
    f = [x * y for x, y in zip(knots, g)]
    a = [x * y for x, y in zip(knots, dg)]
    G, der = [], []
    F, H = [], []
    for j in range(Q):
        ef, eg, eh, ed = radial_error(knots[j], knots[j + 1], k, h)
        fj = coeff(f, j, ef)
        gj = coeff(g, j, eg)
        if mode == "infty":
            cap = knots[j : j + 2]
            cap = [cap[0], sum(cap) / 2, cap[1]] if j < N else [z] * 3
            fj = [x.union(y) for x, y in zip(fj, cap)]
            gj = [x.union(o if j < N else z) for x in gj]
        F.append(fj)
        if j < L:
            G.append(gj)
            der.append(coeff(dg, j, ed))
        if j < m:
            H.append(coeff(a, j, eh))
    return G, der, F, H


def primitive(F, h, side):
    """Cubic Bernstein coefficients of a one-sided primitive."""
    D = [[] for _ in range(4)]
    v = z
    for row in F:
        D[0].append(v)
        for j, x in enumerate(extreme(row, side)):
            v = v + x * h / 3
            D[j + 1].append(v)
    return D


@lru_cache(None)
def weights():
    """Integrals of products of quadratic and cubic Bernstein functions."""
    return [
        [o * comb(2, i) * comb(3, k) / (6 * comb(5, i + k)) for i in range(3)] for k in range(4)
    ]


def poly(X):
    return [
        arb_poly([sum(t * v for t, v in zip(s, row)) for s in reversed(X)]) for row in weights()
    ]


def dpoly(D, L):
    """Extend the primitive evenly across zero for the reflected term."""
    return [arb_poly(D[3 - i][:L][::-1] + D[i]) for i in range(4)]


def conv(P, Q, m, L, h):
    """The coefficients at m+L-1 ± i implement the two translates."""
    t = m + L - 1
    a = sum((x * y for x, y in zip(P, Q)), arb_poly())
    return [(a[t + i] - a[t - i]) * h * 3 / 2 for i in range(L + 1)]


def bounds(N, R, S, a, b, mode):
    """Enclose the signed linear part, its slope correction or the high-k bound."""
    k = a if mode == "infty" else a.union(b)
    L = R * N
    m = S * N
    h = o / N
    G, dg, F, H = data(N, m, L, k, mode)
    D = {s: dpoly(primitive(F, h, s), L) for s in [-1, 1]}
    xs, ds = [], []
    for s in [-1, 1]:
        xp = poly([extreme(row, s) for row in F[:m]])
        xs.append(conv(xp, D[s], m, L, h))
        if mode == "slope":
            # H is positive on the inside and negative on the outside.
            # On the outer part both inputs use the opposite bound.
            positive = poly([extreme(row, s) for row in H[:N]])
            negative = poly([[z] * 3] * N + [extreme([-x for x in row], -s) for row in H[N:]])
            plus = conv(positive, D[s], N, L, h)
            minus = conv(negative, D[-s], m, L, h)
            ds.append([2 * (u - v) for u, v in zip(plus, minus)])
    r = arb(R)
    s = arb(S)
    # Missing positive and negative contributions for source radii above S.
    delta = 3 * s ** (3 - 2 * a) / (2 * a - 3) * (1 - r / s) ** (-a)
    A = [x.union(y + i * h * delta) for i, (x, y) in enumerate(zip(*xs))]
    B = []
    if mode == "slope":
        eps = 2 * delta * (s.log() + 1 / (2 * a - 3))
        B = [(x - i * h * eps).union(y) for i, (x, y) in enumerate(zip(*ds))]
    # Integrate the products of three quadratic Bernstein enclosures.
    cs = [
        [o * comb(4, i) * comb(2, j) / (7 * comb(6, i + j)) for j in range(3)] for i in range(5)
    ]
    ps = [[o * comb(2, i) * comb(2, j) / comb(4, i + j) for j in range(3)] for i in range(3)]

    def pair(u, v):
        x = [z] * 5
        for i in range(3):
            for j in range(3):
                x[i + j] += u[i] * v[j] * ps[i][j]
        return x

    def avg(u, v):
        return sum(x * sum(y * c for y, c in zip(v, row)) for x, row in zip(u, cs))

    total = z
    for j in range(L):
        xi = coeff(A, j, 9 * h * h / 4)
        xx = pair(xi, xi)
        if mode in ["infty", "high"]:
            total += 3 * avg(xx, [5 * x - 3 for x in G[j]])
        elif mode == "low":
            total += 9 * avg(xx, [2 * x - 1 for x in G[j]])
        elif mode == "slope":
            slope = pair(xi, coeff(B, j, 18 * h * h / 4))
            total += 18 * avg(slope, [2 * x - 1 for x in G[j]])
            if j >= N:
                total += 18 * avg(xx, dg[j])
        else:
            raise ValueError
    total *= h
    if mode == "low":
        return total.upper()
    # Only a lower bound on the exterior integral is needed.
    M = 2 * (1 + 3 / (a - 3)) * 2**a
    tail = r ** (3 - 2 * a) / (2 * a - 3)
    if mode == "slope":
        e = 18 * (
            M * M * r ** (3 - 3 * a) / (3 * a - 3) * (r.log() + 1 / (3 * a - 3))
            + 2 * M / 3 * (1 - 1 / r) ** (-a) * tail
        )
    else:
        e = 9 * M * M * tail
    return (total - e).lower()


def certify():
    def sweep(mode, ks):
        values = [bounds(64, 8, 13, a, b, mode) for a, b in pairwise(ks)]
        worst = max(values) if mode == "low" else min(values)
        print(mode, worst.str(10))
        return worst

    low = sweep("low", [o * j / 8 for j in range(24, 37)])
    slope = sweep("slope", [o * j / 8 for j in range(36, 55)])
    local = sweep("slope", [arb(545995) / 100000, arb(545996) / 100000])
    high = sweep(
        "high", [o * j / 8 for j in range(54, 65)] + [arb(k) for k in [9, 10, 11, 12, 16, 24, 32]]
    )
    uniform = sweep("infty", [o * 32, o * 32])
    assert low < -o / 10
    assert slope > o / 50 and local > o / 4
    assert high > o / 100 and uniform > o / 100


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    certify()
