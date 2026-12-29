"""Exact finite laws and numerical diagnostics for the forecast bounds."""

from collections import defaultdict
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import product
from math import atan, exp, isclose, pi, sqrt
from random import Random


def conditional(coefficients, start_sign, phase, n):
    """Return the law of the displacement divided by n."""
    law = {(start_sign, 0): F(1)}
    for t in range(n):
        c = coefficients[(phase + t) % len(coefficients)]
        nxt = defaultdict(F)
        for (previous, s), mass in law.items():
            for step in (-1, 1):
                nxt[step, s + step] += mass * (1 + c * previous * step) / 2
        law = nxt
    ans = defaultdict(F)
    for (_, s), mass in law.items():
        if mass:
            ans[F(s, n)] += mass
    assert sum(ans.values()) == 1
    return ans


def dominating(laws):
    support = sorted(set().union(*laws), reverse=True)
    tails = [F(0)] * len(laws)
    top = F(0)
    ans = {}
    for x in support:
        tails = [t + dist.get(x, F(0)) for t, dist in zip(tails, laws)]
        z = max(tails)
        if z > top:
            ans[x] = z - top
        top = z
    assert sum(ans.values()) == 1
    return ans


def combine(law, op):
    ans = defaultdict(F)
    for x, u in law.items():
        for y, v in law.items():
            ans[op(x, y)] += u * v
    return ans


def potential(law):
    return 2 * sum(x * mass for x, mass in combine(law, max).items())


def exact_profiles(coefficients):
    """A periodic Markov rule with conditional mean c_t times the last sign."""
    previous = None
    for j in range(6):
        n = 2**j
        laws = [conditional(coefficients, sign, phase, n)
                for sign in (-1, 1) for phase in range(len(coefficients))]
        p = max(max(v.values()) for v in laws)
        d = dominating(laws)
        assert max(d.values()) <= p
        if previous is not None:
            assert dominating([d, previous]) == previous
        previous = combine(d, lambda a, b: (a + b) / 2)
        abs_gap = combine(d, lambda a, b: abs(a - b))
        cost = sum(x * v for x, v in combine(abs_gap, min).items()) / 2
        assert potential(d) - potential(previous) == cost
        f = 1 / (n * p)
        assert f <= 32 * cost + F(4, n)
        if p <= F(1, 4):
            assert sum(v for x, v in abs_gap.items() if x >= f / 4) >= F(1, 2)
            assert f <= 32 * cost


def envelope(values):
    r = D('0.5').sqrt()
    current = D(1)
    out = []
    for i, v in enumerate(values):
        if i:
            current *= r
        current += v
        out.append(current)
    return out


def allocation(b, raw):
    q = envelope(b)
    scale = max(sum(raw[i:]) / u for i, u in enumerate(q))
    f = [v / scale for v in raw]
    drops = [v - u for v, u in zip(b, b[1:] + [D(0)])]
    p = envelope(drops)
    a = [d / 2 + (x / 16 if x > 8 * y else 0)
         for d, x, y in zip(drops, f, p)]
    budget = envelope(a)
    eps = D('1e-50')
    for m, x in enumerate(f):
        assert min(a) >= 0
        assert sum(a[m:]) <= b[m] + eps
        assert x <= 16 * budget[m] + eps
        assert sum(budget[m:]) <= 4 * q[m] + eps
    return any(x > 8 * y for x, y in zip(f, p))

def gaussian_check(rng, k):
    """Project the future Gaussian vector and keep only entirely fresh windows."""
    g = [rng.gauss(0, 1) for _ in range(k)]
    y = sum(g) / sqrt(k)
    projected = [v - y / sqrt(k) for v in g]
    weights = []
    for i in range(2, (k - 1).bit_length() + 1):
        length = 2**(i - 2)
        c = sqrt(length / k)
        a = 2**(-i / 2 - 1) / pi
        for t in range(length, k + 1):
            z = sum(projected[t - length:t]) / sqrt(length)
            assert isclose(z + c * y, sum(g[t - length:t]) / sqrt(length),
                           abs_tol=1e-10)
            weights.append((a, z, c))

    def mean(x):
        return sum(a * atan(z + c * x) for a, z, c in weights)

    w = sum(a * c for a, z, c in weights)
    residual = sum(a * c * z**2 for a, z, c in weights)
    slope = sum(a * c / (1 + (z + c * y)**2) for a, z, c in weights)
    h = 1e-5
    assert isclose((mean(y + h) - mean(y - h)) / (2 * h),
                   slope, rel_tol=1e-7, abs_tol=1e-9)
    assert exp(-y * y / 2) * w**2 <= (5 * w + 2 * residual) * slope


def check():
    for a, b in product((F(-1), F(-2, 3), F(0), F(3, 4), F(1)), repeat=2):
        exact_profiles((a, b))
    rng = Random(199804)
    with localcontext() as ctx:
        ctx.prec = 70
        assert allocation([D(1)] * 40, [D(j == 15) for j in range(40)])
        for _ in range(80):
            b = sorted([D(rng.randrange(10)) / 10 for _ in range(32)], reverse=True)
            raw = [D(rng.randrange(1, 20)) / (2**rng.randrange(30)) for _ in b]
            allocation(b, raw)
        allocation([D(0)] * 32, [D('0.5')**j for j in range(32)])
    for k in (1, 2, 3, 7, 8, 9, 31, 32, 33, 64, 129):
        for _ in range(8):
            gaussian_check(rng, k)
    print("Exact stochastic orders and costs passed.")
    print("Allocation and Gaussian projection diagnostics passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    check()
