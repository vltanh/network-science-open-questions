"""Finite deletion identities, signed Poisson weights and numerical bound checks."""

from fractions import Fraction as Q
from math import comb, erfc, exp, factorial, fsum, isclose, log, pi, sqrt


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s-1) & mask


def deletion():
    """Use all basis tests on each subconfiguration."""
    weights = [Q(i, 23) for i in (1, 1, 7, 10, 19)]
    r = Q(11, 7)
    for mask in range(1 << len(weights)):
        points = [(1 << j, x) for j, x in enumerate(weights) if mask >> j & 1]
        for test in subsets(mask):
            def f(s):
                return int(s == test)

            h = {s: sum((-1)**((s ^ u).bit_count()) * f(u) for u in subsets(s))
                 for s in subsets(mask)}
            assert sum(h.values()) == f(mask)
            mass = {s: sum(x for bit, x in points if s & bit) for s in h}
            score = sum(h[s]*(r*m+m*m*Q(1,2)) for s, m in mass.items())
            d = sum(x*(f(mask)-f(mask & ~i)) for i, x in points)
            dd = sum(x*y*(f(mask)-f(mask & ~i)-f(mask & ~j)+f(mask & ~i & ~j))
                     for i, x in points for j, y in points)
            assert score == r*d + dd*Q(1,2)


def signed(lam):
    """Check the signed factorial correction against explicit Poisson weights."""
    probs = [exp(-lam)*lam**k/factorial(k) for k in range(120)]
    q = [p*((k-lam)**2-lam) for k, p in enumerate(probs)]
    for j in range(7):
        value = fsum(comb(k,j)*v for k, v in enumerate(q))
        expected = lam**j * j**2 / factorial(j)
        assert isclose(value, expected, abs_tol=1e-12, rel_tol=1e-12)
    return fsum(map(abs, q))


def gamma_tail(r, b):
    """V_j from the upper incomplete gamma recurrence at b/2."""
    y = b/2
    g = {2: sqrt(pi)*erfc(sqrt(y))}
    g[3] = g[2]/2 + sqrt(y)*exp(-y)
    for j in (1, 0):
        g[j] = (g[j+1]-y**(j-1.5)*exp(-y))/(j-1.5)
    return [(2/r**2)**(j-1.5)*g[j]/sqrt(2*pi) for j in range(4)]


def example(r):
    # Find a cutoff with Poisson mean one.
    lo, hi = 1., 12*log(r)
    for _ in range(65):
        b = (lo+hi)/2
        if gamma_tail(r, b)[0] > 1:
            lo = b
        else:
            hi = b
    mean, a, c, d = gamma_tail(r, b)
    assert b >= 16 and abs(mean-1) < 1e-8
    bound = r*a*a+a*c+2*a**3/3 + r*c/2 + d/6
    scale = b**2/r**3
    assert bound > scale/(2*exp(1))
    print(f"{r:.0e}   {b:.5f}   {bound:.8g}   {bound/scale:.6f}   {scale/(2*exp(1)):.8g}")
    return bound/scale


if __name__ == "__main__":
    deletion()
    for mean in (.125, .75, 2.5, 9.):
        signed(mean)
    assert isclose(signed(1.), 2*exp(-1), rel_tol=1e-14)
    print("r       r²a        upper bound   scaled     asymptotic equivalent")
    rows = [example(r) for r in (1e3, 1e5, 1e8, 1e12)]
    assert all(u > v > 1.5 for u, v in zip(rows, rows[1:]))
