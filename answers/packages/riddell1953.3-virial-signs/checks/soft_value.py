"""Enclose the inverse-power coefficient at k=5.45996 with Gaussian quadrature."""

from functools import lru_cache
from math import comb

from flint import arb, arb_mat, ctx

ctx.prec = 288
ctx.threads = 3
N = 8
n = 16
R, T = 28, 8
L = 11
k = arb(136499) / 25000
o = arb(1)
z = arb(0)
m = 2 * n - 2
c = o / 5
b = (1 + c) ** (-k) * (k * c.asin()).cos()
V = 1 + 3 / (k - 3)
M = (m / (k * b * o.exp())) ** (1 / k) / c
eps = 4 * comb(m + 2, 2) * (M / (4 * N)) ** m
Vq = V + R**3 * eps
print("M", M.str(9), "eps", eps.str(9))
nodes, weights = zip(*(arb.legendre_p_root(n, i, weight=True) for i in range(n)))
u = [(1 - v) / 2 for v in nodes]
r = [(j + v) / N for j in range(R * N) for v in u]
p = [3 * v * v * weights[i % n] / (2 * N) for i, v in enumerate(r)]
g = [1 - (-(v ** (-k))).exp() for v in r]
w = [v * t for v, t in zip(p, g)]
order = [-(2 * j + 2) / k for j in range(L + 1)]
twopower = 2 ** (-order[0])


@lru_cache(None)
def primitive(h, i, index, s, allmom):
    """Primitives at (h+u_i+s*u_j)/N of t^(2m+1) times g or g²."""
    if h == 0 and i == index and s == -1:
        return [z] * (L + 2 if allmom else 1)
    t = (h + u[i] + s * u[index]) / N
    assert t > 0
    d = t ** (-k)
    # The exponential integral is at most its endpoint exponential
    # times the primitive of the power of the radius.
    a = t * t
    b = a
    vals = []
    for j in range(L + 1 if allmom else 1):
        y = b / (2 * j + 2)
        if d > 200:
            err = arb(0, y * (-d).exp())
        else:
            err = d.gamma_upper(order[j]) / k
        vals.append(y - err)
        if j == 0:
            e0 = err
        b *= a
    if allmom:
        e2 = (
            arb(0, a / 2 * (-2 * d).exp())
            if d > 200
            else (2 * d).gamma_upper(order[0]) * twopower / k
        )
        vals.append(a / 2 - 2 * e0 + e2)
    return vals


def moments(i, j, allmom):
    a, u0 = divmod(i, n)
    b, v0 = divmod(j, n)
    hi = primitive(a + b, u0, v0, 1, allmom)
    lo = primitive(a - b, u0, v0, -1, allmom)
    return [v - t for v, t in zip(hi, lo)]


def legendre():
    p = [[o], [z, o]]
    for ell in range(1, L):
        p.append(
            [
                ((2 * ell + 1) * x - ell * y) / (ell + 1)
                for x, y in zip([z] + p[ell], p[ell - 1] + [z, z])
            ]
        )
    return [[(j, x) for j, x in enumerate(a) if j % 2 == i % 2] for i, a in enumerate(p)]


polys = legendre()


def angular(A, B, val):
    # Normalize moments of successive powers of the cosine.
    vals = [val[0] / B]
    powers = [o]
    factor = 1 / B
    for ell in range(1, L + 1):
        powers.append(powers[-1] * A)
        factor /= B
        vals.append(
            factor
            * sum(((-1) ** i * comb(ell, i)) * powers[ell - i] * val[i] for i in range(ell + 1))
        )
    return [sum(x * vals[j] for j, x in p) for p in polys]


def evaluate():
    count = T * N * n
    matrix = [arb_mat(count, count) for ell in range(L + 1)]
    # H is the squared Hilbert-Schmidt norm before angular truncation.
    H = z
    q = [z] * len(r)
    for i, t in enumerate(r):
        for j in range(i + 1):
            s = r[j]
            B = 2 * t * s
            val = moments(i, j, i < count)
            if i < count:
                zeta = angular(t * t + s * s, B, val)
                H += w[i] * w[j] * val[-1] / B * (1 if i == j else 2)
                wt = (w[i] * w[j]).sqrt()
                for a, jl in zip(matrix, zeta):
                    a[i, j] = a[j, i] = wt * jl
                mean = zeta[0]
            else:
                mean = val[0] / B
            q[i] += w[j] * mean
            if i != j:
                q[j] += w[i] * mean
    C = sum(v * t * t for v, t in zip(p, q))
    D = sum(v * t * t for v, t in zip(w, q))
    print("C", C.str(12), "D", D.str(12), "linear", (6 * D - 3 * C).str(12), "energy", H.str(12))
    # Bounds for radial quadrature and omitted spatial tails.
    err3 = 3 * R**3 * Vq**2 * eps
    tc = 12 * V**2 * 2 ** (2 * k) * R ** (3 - 2 * k) / (2 * k - 3)
    ts = 9 * V**2 * 3**k * R ** (3 - 2 * k) / (2 * k - 3)
    tk = 36 * V**2 * 2 ** (2 * k) * T ** (3 - 3 * k) / (3 * k - 3)
    e3 = arb(0, 3 * T**3 * Vq**2 * eps)
    e2 = arb(0, 2 * T**3 * Vq * eps)
    linear = 6 * D - 3 * C + arb(0, 9 * err3 + 3 * (tc + 2 * ts))
    # The matrix traces use ball arithmetic at lower precision.
    ctx.prec = 96
    residual = H + e2
    K = z
    for j, a in enumerate(matrix):
        square = a * a
        hs = square.trace() + e2
        trace = (square * a).trace() + e3
        K += (2 * j + 1) * trace
        residual -= (2 * j + 1) * hs
        print("harmonic", j, "trace", trace.str(9), "K", K.str(12), "residual", residual.str(12))
    assert residual > 0 and residual < arb("0.000082")
    tail = residual * (residual / (2 * L + 3)).sqrt()
    print("angular tail", tail.str(12), "radial K", tk.str(12), "C", tc.str(12), "s", ts.str(12))
    K += arb(0, tail + tk)
    print("L", linear.str(14), "K", K.str(14))
    print("Delta bounds", (linear - K).lower().str(12), (linear - K).upper().str(12))
    assert linear - K > arb("5.9e-7") and linear - K < arb("1.34e-6")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    evaluate()
