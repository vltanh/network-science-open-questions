"""Rational tests for the diameter estimate and the activity radius."""

from fractions import Fraction as F
from math import factorial


def diameter():
    # Coefficient of the diameter after averaging the projected length.
    assert F(3, 8) * (1 - F(1, 12) - F(7, 900)) > F("0.34")
    # Use the bound u_m >= 1.77^((m-2)/3) for m >= 7.
    for m, cube in [
        (3, F("1.77") ** 3),
        (4, F("2.64") ** 3),
        (5, F("2.64") ** 3),
        (6, F("1.77") ** 6),
        (7, F("1.77") ** 5),
    ]:
        bound = F("1.05") if m == 3 else F("1.07")
        target = (bound - F(11, 16)) / F("0.34")
        target *= F(3 * m + 1, 3 * m)
        assert target ** (18 * m) < cube**2 * F(32, 15) ** (3 * m)


def multiply(p, q, n):
    return [sum(p[i] * q[j - i] for i in range(j + 1)) for j in range(n)]


def inverse(b4, b5):
    # Coefficients through order five, checked by direct composition.
    u = [
        F(1),
        F(1),
        F(81, 64),
        F(83, 48) + b4 / 384,
        F(59375, 24576) + 5 * b4 / 384 - 5 * b5 / 16384,
    ]
    q = [F(0)] + [v / (j + 1) for j, v in enumerate(u)]
    w = [F(0)] + u
    power = [F(1)] + [F(0)] * 5
    expanded = [F(0)] * 6
    for j, b in enumerate([1, 4, 10, b4, b5]):
        power = multiply(w, power, 6)
        expanded = [c + b * v / (-8) ** j for c, v in zip(expanded, power)]
    assert expanded == q
    a = F(11, 16)
    b = F(207, 512) + b4 / 256
    c = F(3607, 12288) + 143 * b4 / 12288 - b5 / 2048
    ej = [F(1), a, b + a**2 / 2, c + a * b + a**3 / 6]
    contact = multiply(u, ej, 4)
    assert [u[0]] + [v - w / 2 for v, w in zip(u[1:], contact)] == q[1:]


def coefficient():
    # Exact formula for the fourth and the cited fifth-order upper bound.
    b4 = F("18.364")
    b5 = 4**4 * F("0.1126")
    for fourth in [b4, F(19), F(0)]:
        for fifth in [b5, F(0)]:
            inverse(fourth, fifth)
    u3 = F(83, 48) + b4 / 384
    u4 = F(59375, 24576) + 5 * b4 / 384 - 5 * b5 / 16384
    assert F("1.77") < u3 and F(83, 48) + F(19, 384) < F("1.78")
    assert F("2.64") < u4
    assert F(207, 512) + b4 / 256 > F("0.476")
    assert F(3607, 12288) + 143 * b4 / 12288 - b5 / 2048 > F("0.493")
    assert F("0.493") - F("1.07") * F(81, 192) > F("0.041")
    assert F("0.020") * F("1.78") / 4 < F("0.009")


def scale():
    n, z = 5000, 10**12
    w = z
    for j in range(2 * n):
        assert 3 * w * n > 5 * z * (j + 1)
        q = F(j, n)
        x = min(F(3, 5), q * z / w)
        g = F("1.07") * q - F("0.3825") * x - F("0.059") * x**2
        g += F("0.041") * x**3 - F("0.009") * x**4
        assert g >= 0
        y = F(int(10**6 * g), 10**6)
        step = sum(y**i / factorial(i) for i in range(13))
        w += int(z * step / (2 * n))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    coefficient()
    diameter()
    scale()
    print("Contact coefficients, diameter gains and activity comparison verified.")
