"""Finite bounds for matching ratios given an absolute contraction estimate."""

from fractions import Fraction as Q
from math import comb


def collision_cost(n, t, beta, rho):
    """Sum the charges for walks of length n, grouped by collision gap."""
    r = [Q(1), beta] + [t + beta * rho**j for j in range(n - 1)]
    return 2 * sum(r[g] * min(r[i], r[n-g-i]) for g in range(1, n)
                   for i in range(n - g + 1))


def interval(order, degree, contraction, steps):
    """Return rational bounds on R for unit edges, or None if the test is inconclusive."""
    if order < 2 or order % 2 or not 0 < degree < order or steps < 3:
        raise ValueError("Require even order, positive feasible degree, and steps >= 3.")
    rho = Q(contraction)
    if not 0 <= rho <= 1:
        raise ValueError("Use an absolute contraction bound in [0, 1].")
    t, beta = Q(1, order), Q(1, degree)
    lengths = (steps - 1, steps)
    low = min(t - beta * rho**(j-2) - collision_cost(j, t, beta, rho) for j in lengths)
    if low <= 0:
        return None
    high = t + beta * rho**(steps - 3)
    factor = Q(comb(order, 2), degree)
    return factor * low / (high + low * beta), factor * high / low


def test_bound():
    n, d = 10**12, 10**4
    t, beta, rho = Q(1, n), Q(1, d), Q(1, 2)
    for j in (80, 81):
        assert collision_cost(j, t, beta, rho) + beta * rho**(j - 2) < t * Q(6, 100)
        assert beta * rho**(j - 2) < t / 1000
    a, b = interval(n, d, rho, 81)
    reference = Q(comb(n, 2), d)
    assert Q(93, 100) * reference <= a < b <= Q(107, 100) * reference
    assert interval(n, d, 1, 81) is None
    # For K_n the exact near-perfect ratio is n/2.
    for n in (100, 256, 1000):
        a, b = interval(n, n - 1, Q(1, n - 1), 5)
        assert a <= Q(n, 2) <= b


if __name__ == "__main__":
    test_bound()
    print("Finite spectral bounds passed.")
