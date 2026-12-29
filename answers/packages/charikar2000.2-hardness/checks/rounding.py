"""Exact certificate for the mixture of eligibility thresholds."""

from fractions import Fraction as Q


WEIGHTS = (
    531121, 90833, 102740, 69634, 142785, 27540,
    12616, 16867, 3113, 1114, 1637,
)
GOAL = Q(51001, 100000)


def distribution():
    assert sum(WEIGHTS) == 10**6
    for j, weight in enumerate(WEIGHTS):
        a = Q(10 + j, 10)
        for c in (a, 1 / a):
            yield c, Q(weight, 2 * 10**6)


def coefficients(c, r):
    """Coefficients in the basis r, 1, 1/r on the interval containing r."""
    k = Q(7, 44) / (c + 1 / c)
    if r <= c * c:
        return 1 / (2 * c), k / (c * c), Q(0)
    if r <= c * c + 1:
        return Q(0), c / 2 - k, k * (1 + c * c)
    return Q(0), c / 2, Q(0)


def profile(c, r):
    m = min(r / c, c)
    return m / 2 + Q(7, 44) * m * max(Q(0), m - (r - 1) / c) / ((c + 1 / c) * r)


def check_mixture():
    law = tuple(distribution())
    assert sum(prob for _, prob in law) == 1
    grid = sorted({Q(1)} | {c * c + j for c, _ in law for j in (0, 1) if c * c + j >= 1})
    assert grid[-1] == 5
    assert all(Q(1, 2) <= c <= 2 and prob >= 0 for c, prob in law)
    for lo, hi in zip(grid, grid[1:]):
        A, B, C = Q(0), -GOAL, Q(0)
        for c, prob in law:
            a, b, d = coefficients(c, (lo + hi) / 2)
            for r in (lo, hi, (lo + hi) / 2):
                assert a * r + b + d / r == profile(c, r)
            A += prob * a
            B += prob * b
            C += prob * d
        assert A >= 0 and C >= 0
        assert A * lo**2 + B * lo + C >= 0
        assert A * hi**2 + B * hi + C >= 0
        if A * lo**2 < C < A * hi**2 and B < 0:
            assert B**2 <= 4 * A * C
    assert sum(prob * c / 2 for c, prob in law) >= GOAL


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimization to enable assertions.")
    check_mixture()
    print("The reciprocal mixture is bounded below by 51001/100000.")
