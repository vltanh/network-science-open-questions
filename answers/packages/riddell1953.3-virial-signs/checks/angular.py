"""Legendre and Gaussian quadrature certificates. Run with python-flint 0.9.0."""

from functools import lru_cache

from flint import arb, ctx

ctx.prec = 288
zero, one = arb(0), arb(1)
half = one / 2
a = arb(3).sqrt() / 2
b = 1 + half
ell = arb(5) / 16

# Absolute allowance for the Gaussian quadrature error of each scalar integral.
eps = arb("0 +/- 1e-10")


def display(name, val):
    print(f"{name:20s} {val.lower().str(13)}  {val.upper().str(13)}", flush=True)


def q(t):
    return (2 - t) ** 2 * (4 + t) / 16


def c(r):
    return r - 3 / (4 * r)


@lru_cache(None)
def rule(n):
    return tuple(
        ((1 + x) / 2, w / 2)
        for x, w in (arb.legendre_p_root(n, k, weight=True) for k in range(n))
    )


def gauss(l, u, n):
    for x, w in rule(n):
        yield l + (u - l) * x, (u - l) * w


def radial(l, u, n):
    for x, w in gauss(l, u, n):
        yield x, w * 3 * x * x


def polys(x, order):
    """P_j(x), including j = 0."""
    p = [one, x]
    for j in range(1, order):
        p.append(((2 * j + 1) * x * p[j] - j * p[j - 1]) / (j + 1))
    return p


def step(x, order):
    """Half the integral of P_j over [x,1]."""
    p = polys(x, order + 1)
    return [(1 - x) / 2] + [(p[j - 1] - p[j + 1]) / (4 * j + 2) for j in range(1, order + 1)]


def lens(s, order):
    """Angular moments of the lens on the shell 1/2 <= s <= sqrt(3)/2."""
    v = c(s)
    d = step(v, order)
    return [-v] + [2 * d[j] for j in range(2, order + 1, 2)]


def moment(m, A, B, d, delta, radius=one):
    """Half integral of (A-Bu)^(m/2) P_j(u) above the cutoff.

    d contains the unweighted moments, delta is the distance at u=1,
    radius is the distance at the cutoff. For the outer piece take
    delta equal to the distance at u=-1 and negate the returned moments.
    """
    limit = radius ** (m + 2)
    z = (limit - delta ** (m + 2)) / (m + 2) / B
    v = (limit * radius * radius - delta ** (m + 4)) / (m + 4) / B
    p = [z, (A * z - v) / B]
    for j in range(1, len(d) - 1):
        p.append(
            ((4 * j + 2) * (A * p[j] - limit * d[j]) - B * (2 * j - m - 2) * p[j - 1])
            / (B * (2 * j + m + 4))
        )
    return p


def source_energy(order):
    """Unresolved lens energy weighted by s² and s⁴."""
    m2 = m4 = zero
    for s, w in radial(half, a, 3 * order + 36):
        z = lens(s, order)
        e = z[0] - sum((4 * j + 1) * u * u for j, u in enumerate(z))
        m2 += w * s * s * e
        m4 += w * s**4 * e
    return m2 + eps, m4 + eps


def kernels(t):
    y = q(t)
    return [
        one,
        y,
        y * y,
        (15 * (1 - t) + 2 * t**3) / 32,
        t**3 * (y - ell - 11 * (t - t**5) / 100 + one / 500),
    ]


def central_pairs():
    """Central ball times central ball, and central ball times shell."""
    v = [zero] * 6
    for t, w in radial(zero, one, 12):
        g = w * q(2 * t) / 8
        for j, y in enumerate(kernels(t)):
            v[j] += g * y
    for r, w in radial(half, a, 16):
        for t, wt in gauss(r - half, one, 10):
            g = 2 * w * (-c(r)) * wt * 3 * t * (half**2 - (r - t) ** 2) / (4 * r)
            for j, y in enumerate(kernels(t)):
                v[j] += g * y
        for t, wt in gauss(one, r + half, 10):
            g = 2 * w * (-c(r)) * wt * 3 * t * (half**2 - (r - t) ** 2) / (4 * r)
            v[5] += g * q(t) ** 2
    return v


def pair_block(order):
    """Shell times shell with r >= s. Reconstruct both halves by symmetry."""
    v = central_pairs()
    for r, wr in radial(half, a, 5 * order + 58):
        y = [(4 * j + 1) * t for j, t in enumerate(lens(r, order))]
        for s, ws in radial(half, r, 3 * order + 32):
            d = step((r * r + s * s - 1) / (2 * r * s), order)
            weights = [t * u for t, u in zip(y, lens(s, order))]

            def use(m, outer=False, r=r, s=s, d=d, weights=weights):
                z = moment(m, r * r + s * s, 2 * r * s, d, r + s if outer else r - s)
                z = sum(t * x for t, x in zip(weights, z[::2]))
                return -z if outer else z

            m0 = sum(t * x for t, x in zip(weights, d[::2]))
            m1, m2, m3, m4, m6, m8 = (use(m) for m in [1, 2, 3, 4, 6, 8])
            o0 = weights[0] - m0
            o1, o2, o3, o4, o6 = (use(m, True) for m in [1, 2, 3, 4, 6])

            def quadratic(x0, x1, x2, x3, x4, x6):
                return x0 - 3 * x1 / 2 + 9 * x2 / 16 + x3 / 8 - 3 * x4 / 32 + x6 / 256

            terms = [
                m0,
                m0 - 3 * m1 / 4 + m3 / 16,
                quadratic(m0, m1, m2, m3, m4, m6),
                (15 * (m0 - m1) + 2 * m3) / 32,
                m3 * (1 - ell + one / 500) - 43 * m4 / 50 + m6 / 16 + 11 * m8 / 100,
                quadratic(o0, o1, o2, o3, o4, o6),
            ]
            for j, t in enumerate(terms):
                v[j] += 2 * wr * ws * t
    return [t + eps for t in v]


def pairs(order):
    e2, _ = source_energy(order)
    L = (order + 2) * (order + 3)
    display("lens energy r²", e2)
    raw = pair_block(order)
    for name, val, C in zip(["Y", "Y1", "Y2", "YF", "YJ", "Y5"], raw, [4, 4, 4, 2, 1, 1]):
        z = val + arb(0, (C * e2 / L).upper())
        display(name, z)
        lower, upper = {
            "Y": ("0.079178", "0.079185"),
            "Y1": ("0.043297", "0.043304"),
            "Y2": ("0.025372", "0.025378"),
            "YF": ("0.015318", "0.015321"),
            "YJ": ("0.002308", "0.002310"),
            "Y5": ("0.001046", "0.001048"),
        }[name]
        assert arb(lower) < z < arb(upper)


def lens_fields(r, region, order, need_q):
    """Moments of the lens convolved with the ball and with q times the ball."""
    h, g = [zero] * (order // 2 + 1), [zero] * (order // 2 + 1)
    if region == "far":
        return h, g
    if region == "inner":
        assert not need_q
        h[0] = ell
        lower = 1 - r
    elif region == "shell":
        for t, w in gauss(r - half, one, 6):
            z = 3 * w * t * (half**2 - (r - t) ** 2) / (4 * r)
            h[0] += z
            g[0] += z * q(t)
        lower = half
    else:
        assert region == "outer"
        lower = r - 1
    for s, w in radial(lower, a, 3 * order + 32):
        u = lens(s, order)
        A, B = r * r + s * s, 2 * r * s
        d = step((A - 1) / B, order)
        if need_q:
            m1 = moment(1, A, B, d, r - s)
            m3 = moment(3, A, B, d, r - s)
            for j, v in enumerate(u):
                k = 2 * j
                g[j] += w * v * (d[k] - 3 * m1[k] / 4 + m3[k] / 16)
        if region == "inner":
            d[0] -= 1
        for j, v in enumerate(u):
            h[j] += w * v * d[2 * j]
    return h, g


def wedge(order):
    """Doubly rooted edge probability on the lens, with the roots integrated."""
    total = ell**2 * (1 - a) ** 3
    tail = zero
    for l, u, region in [(1 - a, one / 4, "inner"), (one / 4, half, "inner"), (half, a, "shell")]:
        n = 13 * order + 168 if region == "shell" else 10 * order + 144
        for r, w in radial(l, u, n):
            h, _ = lens_fields(r, region, order, False)
            if region == "inner":
                total += w * sum((4 * j + 1) * t * t for j, t in enumerate(h))
            else:
                f = [(4 * j + 1) * t for j, t in enumerate(h)]
                residues = [zero] * len(f)
                part = zero
                for x, v in gauss(zero, -c(r), order + 1):
                    values = polys(x, order)[::2]
                    y = sum(t * p for t, p in zip(f, values))
                    part += v * y * y
                    for j, p in enumerate(values):
                        residues[j] += v * y * p
                total += w * part
                tail += w * (part - sum((4 * j + 1) * t * t for j, t in enumerate(residues)))
    _, e4 = source_energy(order)
    err = 4 * e4.sqrt() / ((order + 2) * (order + 3) - 1)
    display("wedge raw", total + eps)
    display("field error", err)
    R = total + eps + arb(0, (2 * err * (tail + eps).sqrt() + err**2).upper())
    display("R", R)
    assert arb(".020552") < R < arb(".020559")


def ball_fields(r, region, order, energy):
    """Moments of an individual ball after translation by 1/2."""
    h, g = [zero] * (order + 1), [zero] * (order + 1)
    h2 = g2 = zero
    if region == "shell":
        intervals = [(r - half, one, True), (one, r + half, False)]
    else:
        intervals = [(r - half, arb(2), False)]
    for l, u, inner in intervals:
        for z, w in gauss(l, u, order + 34 if energy else order + 5):
            x = (r * r + one / 4 - z * z) / r
            y = q(z)
            if inner:
                v = (30 * (2 - z) - 18 * z**2 + 4 * z**3) / 128 + 9 * z**4 / 320 - z**6 / 2240
            else:
                v = (
                    z**7 - 63 * z**5 + 210 * z**4 + 315 * z**3 - 2037 * z**2 + 2240 * z - 324
                ) / (2240 * z)
            t = w * z / r
            if energy:
                h2 += t * y * y
                g2 += t * v * v
            for j, p in enumerate(polys(x, order)):
                if energy or j % 2 == 0:
                    h[j] += t * y * p
                    g[j] += t * v * p
    if energy:
        h2 -= sum((2 * j + 1) * t * t for j, t in enumerate(h))
        g2 -= sum((2 * j + 1) * t * t for j, t in enumerate(g))
    return h[::2], g[::2], h2, g2


def union_fields(r, region, order, energy):
    bh, bg, h2, g2 = ball_fields(r, region, order, energy)
    lh, lg = lens_fields(r, region, order, energy)
    return ([2 * z - t for z, t in zip(bh, lh)], [2 * z - t for z, t in zip(bg, lg)], h2, g2)


def surface(r, region, order, energy):
    h, g, h2, g2 = union_fields(r, region, order, energy)
    if region != "shell" and not energy:
        return h
    f, z = [zero] * len(h), [zero] * len(g)
    H = [(4 * j + 1) * t for j, t in enumerate(h)]
    Z = [(4 * j + 1) * t for j, t in enumerate(g)]
    square = cube = mixed = gsquare = zero
    u = c(r) if region == "shell" else one
    for x, v in gauss(zero, u, 3 * order // 2 + 1 if energy else order + 1):
        p = polys(x, order)[::2]
        y = sum(t * k for t, k in zip(p, H))
        for j, k in enumerate(p):
            f[j] += v * y * k
        if energy:
            a1 = sum(t * k for t, k in zip(p, Z))
            square += v * y * y
            cube += v * y * y * y
            mixed += v * y * a1
            gsquare += v * a1 * a1
            for j, k in enumerate(p):
                z[j] += v * a1 * k
    if not energy:
        return f
    tail_h = square - sum((4 * j + 1) * t * t for j, t in enumerate(f))
    tail_g = gsquare - sum((4 * j + 1) * t * t for j, t in enumerate(z))
    return square, cube, mixed, tail_h, tail_g, 4 * h2, 4 * g2


def exterior(order):
    values = [zero] * 7
    for l, u, region in [(a, b, "shell"), (b, 1 + a, "outer"), (1 + a, b + 1, "far")]:
        n = 15 * order + 200 if region == "shell" else 11 * order + 176
        for r, w in radial(l, u, n):
            for j, t in enumerate(surface(r, region, order, True)):
                values[j] += w * t
    A, S, Z, T, W, B, C = [t + eps for t in values]
    _, e4 = source_energy(order)
    loss = 4 * e4.sqrt() / ((order + 2) * (order + 3) - 1)
    dh, dg = loss + B.upper().sqrt(), loss + C.upper().sqrt()
    display("h L2 error", dh)
    display("Q L2 error", dg)
    display("T", T)
    display("W", W)
    display("projected A", A)
    display("projected S", S)
    display("projected Z", Z)
    Amax = A + 2 * dh * T.sqrt() + dh * dh
    Amin = A - 2 * dh * T.sqrt()
    Zmin = Z - dh * W.sqrt() - dg * T.sqrt() - dh * dg
    # The field on the exterior is at most 5/8.
    Smax = S + 3 * dh * (2 * ell) * Amax.sqrt() + (order + 6) * dh * dh
    Smax = S + 3 * dh * (2 * ell * Smax).sqrt() + (order + 6) * dh * dh
    display("A lower", Amin)
    display("A upper", Amax)
    display("Z lower", Zmin)
    display("S upper", Smax)
    assert arb(".148719") < Amin and Amax < arb(".148735")
    assert Smax < arb(".035443") and Zmin > arb(".067645")
    return A, T, dh


def far(r, order):
    """Angular moments of the exterior field beyond 1+a."""
    A = r * r + one / 4
    d = step((A - 4) / r, order)
    u = moment(1, A, r, d, r - half, arb(2))
    v = moment(3, A, r, d, r - half, arb(2))
    return [2 * (d[j] - 3 * u[j] / 4 + v[j] / 16) for j in range(0, order + 1, 2)]


def path_block(order):
    def rows(l, u, n, kind):
        for r, w in radial(l, u, n):
            h = far(r, order) if kind == "far" else surface(r, kind, order, False)
            yield r, [w * t for t in h]

    def matrix(r, h, s, g):
        d = step((r * r + s * s - 1) / (2 * r * s), order)
        return sum(x * t * y for x, t, y in zip(h, d[::2], g))

    # Products except the corner s > 1+a, r < b.
    shell = list(rows(a, b, 10 * order + 190, "shell"))
    outer = list(rows(b, 1 + a, 5 * order + 86, "outer"))
    remote = list(rows(1 + a, b + 1, 3 * order + 58, "far"))
    total = zero
    for i, R in enumerate([shell, outer, remote]):
        for j, S in enumerate([shell, outer, remote]):
            if i > j or (i == 0 and j == 2):
                continue
            for k, (r, v) in enumerate(R):
                w = [(4 * m + 1) * y for m, y in enumerate(v)]
                for l, (s, z) in enumerate(S):
                    if i == j and k < l:
                        break
                    total += (1 if i == j and k == l else 2) * matrix(r, w, s, z)
    for r, v in shell:
        w = [(4 * m + 1) * y for m, y in enumerate(v)]
        for s, z in rows(1 + a, r + 1, 3 * order + 58, "far"):
            total += 2 * matrix(r, w, s, z)
    return total + eps


def path(order, A, T, dh):
    p = path_block(order)
    mx = (
        p
        + 4 * b * b * T / ((order + 2) * (order + 3))
        + 2 * dh * (p + 4 * b * b * T / ((order + 2) * (order + 3)) + A / 4).sqrt()
        + dh * dh
    )
    display("P low modes", p)
    display("P upper", mx)
    assert mx < arb(".065141")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    pairs(48)
    wedge(32)
    path(40, *exterior(40))
