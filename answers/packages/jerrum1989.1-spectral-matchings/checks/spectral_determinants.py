"""Checks for the determinant correction on ordinary and bipartite block models."""

from decimal import Decimal, localcontext
from fractions import Fraction
from math import comb, factorial


def value(r):
    return Decimal(r.numerator) / Decimal(r.denominator)


def block(k, p, bip):
    # The sides each have two equal groups in the bipartite case.
    # The ordinary graph has two equal groups.
    assert k % 2 == 0 and 0 < p < 1
    n = 2 * k
    within = p / (k if bip else k - 1)
    cross = (1 - p) / k
    if bip:
        weights = [(factorial(k) * comb(k, j)) ** 2
                   * cross ** (2 * j) * within ** (2 * k - 2 * j) for j in range(k + 1)]
        reference = Fraction(factorial(n), n ** n)
    else:
        weights = [(Fraction(factorial(k), factorial((k - j) // 2) * 2 ** ((k - j) // 2))) ** 2
                   / factorial(j) * cross ** j * within ** (k - j) if j % 2 == 0 else 0
                   for j in range(k + 1)]
        reference = Fraction(factorial(n), factorial(k) * 2 ** k * (n - 1) ** k)
    partition = sum(weights)
    mean = sum(j * w for j, w in enumerate(weights)) / partition
    ratios = (Fraction(k - mean, k * p), Fraction(mean, k * (1 - p)))
    s = 2 * p - 1
    if bip:
        eigenvalue = s / (1 - s * s)
        diagonal = 0
        determinant = 1 - s * s
    else:
        eigenvalue = s / (1 + s)
        delta = -p / (k - 1)
        diagonal = delta / (1 + delta)
        determinant = (1 + s) * (1 + delta) ** (n - 2) / Fraction(n - 2, n - 1) ** (n - 1)
    kernel = (eigenvalue / n - diagonal / k, -eigenvalue / n)
    offset = p * kernel[0] + (1 - p) * kernel[1]
    error = max(abs(c - (1 + t - offset)) for c, t in zip(ratios, kernel))
    residual = abs(value((partition / reference) ** 2 * determinant).ln()) / 2
    return error, residual


def test_blocks():
    with localcontext() as context:
        context.prec = 38
        for k in (8, 16, 32, 64, 128):
            for bip in (True, False):
                for p in (Fraction(2, 5), Fraction(3, 5), Fraction(3, 4)):
                    error, residual = block(k, p, bip)
                    assert error * k * k < 2
                    assert residual * k < 1
                p = Fraction(1, 2) if bip else Fraction(k - 1, 2 * k - 1)
                assert block(k, p, bip) == (0, 0)


def telescope(k, bip):
    # Exponents in the signed collision sums, before removal of the tails.
    assert k >= 2
    coefficients = [0] * (2 * k + 2)
    coefficients[1] = -1
    if bip:
        for g in range(1, k + 1):
            coefficients[2 * g - 1] += 1
    for m in range(1, k + 1):
        coefficients[2 * m - 1] += m if bip else m + 1
        coefficients[2 * m + 1] -= m + 1
        if not bip:
            coefficients[2 * m - 2] += m - 1
            coefficients[2 * m] -= m + 1
    for j in range(1, 2 * k):
        assert coefficients[j] == (1 if j % 2 else (0 if bip else -1))
    assert coefficients[-1] == -k - 1
    assert coefficients[-2] == (0 if bip else -k - 1)


if __name__ == "__main__":
    test_blocks()
    for k in range(2, 100):
        for bip in (True, False):
            telescope(k, bip)
    print("Block partition, minor and signed collision checks passed.")
