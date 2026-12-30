"""Exact arithmetic for the lattice entropy and finite virial tests."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import factorial, gcd, isqrt, prod


def printed_moments():
    """Trace moments in Hexagon 2612.12373v2, Section 42."""
    return (
        0, 48, -48, 1488,
        -2400, 57024, -108192, 2447760,
        -4935936, 113130048, -233090880, 5511962208,
        -11420879808, 279372401664, -578622798528, 14596916671632,
        -30163462156032, 781113866546304, -1610156213181312, 42605895999961728,
        -87647831419572864,
    )


def spatial_moments(depth):
    """Compute inner products of D^i e_1 and D^j e_1 for i+j up to depth."""
    steps = tuple(v for v in product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == 2)
    gram = [[sum(v[i] * v[j] for v in steps) for i in range(3)] for j in range(3)]
    assert gram == [[8, 0, 0], [0, 8, 0], [0, 0, 8]]
    field = {(0, 0, 0): [1, 0, 0]}
    for _ in range((depth + 1) // 2):
        nxt = {}
        for (x, y, z), (p, q, r) in field.items():
            for a, b, c in steps:
                weight = p * a + q * b + r * c
                if weight:
                    out = nxt.setdefault((x + a, y + b, z + c), [0, 0, 0])
                    out[0] += a * weight
                    out[1] += b * weight
                    out[2] += c * weight
        for left in (field, nxt):
            yield 3 * sum(
                sum(a * b for a, b in zip(row, nxt.get(x, ())))
                for x, row in left.items()
            )
        field = nxt


def fourier_moments(depth, q, generator):
    """Average traces over a finite torus, using Cayley-Hamilton at each frequency."""
    side = 32
    assert depth < side and (q - 1) % side == 0 and gcd(side, q) == 1
    z = pow(generator, (q - 1) // side, q)
    roots = tuple(pow(z, k, q) for k in range(side))
    assert pow(z, side, q) == 1
    assert all(sum(pow(r, j, q) for r in roots) % q == 0 for j in range(1, side))
    modes = tuple(((r + pow(r, -1, q)) % q, (r - pow(r, -1, q)) % q) for r in roots)
    sums = [0] * (depth + 1)
    for i, j, k in combinations_with_replacement(range(side), 3):
        factor = 1 if i == k else 3 if i == j or j == k else 6
        (a, u), (b, v), (c, w) = modes[i], modes[j], modes[k]
        x, y, z = a * (b + c) % q, b * (c + a) % q, c * (a + b) % q
        lxy, lyz, lzx = u * v % q, v * w % q, w * u % q
        tr = x + y + z
        minors = (x * y + y * z + x * z - lxy**2 - lyz**2 - lzx**2) % q
        det = (
            x * y * z + 2 * lxy * lyz * lzx - x * lyz**2 - y * lzx**2 - z * lxy**2
        ) % q
        p0, p1, p2 = 3, tr, (tr * tr - 2 * minors) % q
        sums[1] += factor * p1
        sums[2] += factor * p2
        for index in range(3, depth + 1):
            p0, p1, p2 = p1, p2, (tr * p2 - minors * p1 + det * p0) % q
            sums[index] += factor * p2
    return tuple(x * pow(side**3, -1, q) % q for x in sums[1:])


def traces():
    depth = 21
    values = tuple(spatial_moments(depth))[:depth]
    assert values == printed_moments()
    moduli = {998244353: 3, 2013265921: 31, 469762049: 3}
    assert prod(moduli) > 6 * 8**depth
    for q, generator in moduli.items():
        assert gcd(q, prod(moduli) // q) == 1
        assert fourier_moments(depth, q, generator) == tuple(x % q for x in values)
    assert all(abs(x) <= 3 * 8**j for j, x in enumerate(values, 1))
    return values


def small_log(x):
    assert 1 <= x <= 2
    u = (F(x) - 1) / (x + 1)
    s = sum(2 * u**j / j for j in range(1, 41, 2))
    return s, s + 2 * u**41 / (41 * (1 - u * u))


def log_interval(x):
    assert x >= 1
    n = 0
    x = F(x)
    while x > 2:
        n += 1
        x /= 2
    return tuple(n * a + b for a, b in zip(small_log(2), small_log(x)))


def atan_interval(x):
    assert 0 < x < 1
    s = sum((-1) ** j * x ** (2 * j + 1) / (2 * j + 1) for j in range(24))
    return s, s + x**49 / 49


def small_inputs():
    a, b = atan_interval(F(1, 5))
    c, d = atan_interval(F(1, 239))
    pi_low, pi_high = 16 * a - 4 * d, 16 * b - 4 * c
    den = 10**16
    lower = isqrt(2 * den**2)
    sqrt_low, sqrt_high = F(lower, den), F(lower + 1, den)
    assert sqrt_low**2 < 2 < sqrt_high**2
    angle_high = pi_high / 2 - atan_interval(1 / (2 * sqrt_high))[0]
    fourth = (2707 * pi_low + 438 * sqrt_low - 4131 * angle_high) / (70 * pi_high)
    angle_low = pi_low / 2 - atan_interval(1 / (2 * sqrt_low))[1]
    top = (2707 * pi_high + 438 * sqrt_high - 4131 * angle_low) / (70 * pi_low)
    assert F("18.364") < fourth < top < 19
    assert 37 * sqrt_low - 16 > 36 and 3 * (37 - 16) ** 2 > 36**2
    packing = pi_low / (3 * sqrt_high)
    assert packing > F("0.74048048")
    return F("0.74048048"), pi_low, pi_high


def gaussian_cost(u, pi_low, pi_high):
    """Upper bound on minus the log-probability plus boundary cost."""
    d = 10**16
    low = F(isqrt(int(pi_low * d**2)), d)
    high = F(isqrt(int(pi_high * d**2)) + 1, d)
    assert low**2 <= pi_low < pi_high <= high**2
    # Taylor polynomials of consecutive degrees give opposite bounds.
    integral = sum(
        (-1) ** i * u ** (2 * i + 1) / ((2 * i + 1) * factorial(i)) for i in range(60)
    )
    e = sum((-(u**2)) ** i / factorial(i) for i in range(61))
    p = 2 * integral / high
    assert 0 < p < 1
    return log_interval(1 / p)[1] + u * e / (low * p)


def power_test(k, base, entropy, activity, margin):
    x = F(k, k + 1) ** 3
    # Base applies to the head. The benchmark equals three in the tail.
    centered = [(v - 3) * x**j for j, v in enumerate(base, 1)]
    K = sum(v / j for j, v in enumerate(centered, 1)) + 3 * log_interval(1 / (1 - x))[0]
    barrier = 1 + 3 * log_interval(k + 1)[1] - entropy
    assert K > F("13.58077") and barrier < F("13.54896")
    assert K - barrier > margin
    slope = (
        sum((j + 1) * v / j for j, v in enumerate(centered, 1))
        + 3 * log_interval(1 / (1 - x))[1]
        + 3 * x / (1 - x)
        + small_log(2)[1] / 2
    )
    assert slope < F("107.34") < activity


def verify():
    m = traces()
    q = 8 + F(1, 32)
    trace = sum(F(x, 2 * j) / q**j for j, x in enumerate(m, 1))
    gain = F(7, 2) * small_log(2)[0] - F(3, 2) * log_interval(q / 2)[1] + trace
    assert gain > F("0.5804347")
    h = sum(F(x, 96) / q ** (i + 1) for i, x in enumerate([3, *m[:3]]))
    h += F(m[3], 96) / (q**4 * (q - 8))
    assert h < F(1, 8)
    p, pi_low, pi_high = small_inputs()
    extra = F(3, 2) * (1 - log_interval(9 / (2 * pi_low))[1])
    extra -= 6 * gaussian_cost(F(3, 2), pi_low, pi_high)
    extra -= 3 * gaussian_cost(F(3), pi_low, pi_high)
    assert extra > F("0.1994")
    G = F("0.779")
    assert G < gain + extra
    # Inputs for orders five and six are the cited virial-sign inequalities.
    head = [4, 10, F("18.364"), 4**4 * F("0.1096")]
    prefix = sum((v * p**j - 3) / j for j, v in enumerate(head + [4**5 * F("0.01")], 1))
    entropy = 1 - G + 3 * log_interval(3)[1]
    assert prefix > F("3.90360") and entropy < F("3.51684")
    assert prefix - entropy > F("0.386")
    base = [v * p**j for j, v in enumerate(head + [4**5 * F("0.01")], 1)]
    power_test(84, base, G, 108, F("0.030"))
    # Conditional test. These higher thresholds are hypotheses.
    x = F(36, 37) ** 3
    thresholds = [39, 52, 55]
    probe = sum(v * (x * p) ** j / j for j, v in enumerate(head + thresholds, 1))
    barrier = 1 + 3 * log_interval(37)[1] - G
    assert probe > F("11.07750") and barrier < F("11.05376")
    assert probe - barrier > F("0.020")
    slope = sum(
        (j + 1) * v * (x * p) ** j / j for j, v in enumerate(head + thresholds, 1)
    )
    assert slope + small_log(2)[1] / 2 < F("45.48") < 46
    print("Trace moments, strip entropy, slopes and finite tail implications verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    verify()
