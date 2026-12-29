#!/usr/bin/env python3
"""Rational enclosures of the stationary point and its degree multiplier."""

from fractions import Fraction as Q


def log_interval(w):
    """Bound log(w) by the odd power series with a geometric tail."""
    assert 1 <= w <= 2
    t = (w - 1) / (w + 1)
    r = 20
    lo = 2 * sum(t ** (2*j + 1) / (2*j + 1) for j in range(r))
    hi = lo + 2 * t ** (2*r + 1) / ((2*r + 1) * (1 - t*t))
    return lo, hi


def score_bounds(z):
    """Enclose the degree mean and the stationary equation at positive z."""
    assert 0 < z < 8
    terms = [Q(1)]
    for j in range(1, 26):
        terms.append(terms[-1] * z / (j*j))
    # After j = 25 the successive ratios for a_j and j a_j are below 1/2.
    assert z / (26*25) < Q(1, 2)
    a = sum(terms[:-1])
    b = sum(j*t for j, t in enumerate(terms[:-1]))
    upper_a = a + 2 * terms[-1]
    upper_b = b + 50 * terms[-1]
    mean_lo = b / upper_a
    mean_hi = upper_b / a
    lo2, hi2 = log_interval(Q(2))
    log_lo = 5*lo2 + log_interval(a / 32)[0]
    log_hi = 5*hi2 + log_interval(upper_a / 32)[1]
    return mean_lo, mean_hi, 3*mean_lo - 2*log_hi, 3*mean_hi - 2*log_lo


def main():
    z_lo = Q("7.085552745")
    z_hi = Q("7.085552747")
    mean_lo, _, score_lo, _ = score_bounds(z_lo)
    _, mean_hi, _, score_hi = score_bounds(z_hi)
    assert score_lo > 0 > score_hi
    # The tilted mean increases, so these endpoints enclose the root mean.
    assert Q("0.95481750")**2 < z_lo**2 / (4 * mean_hi**3)
    assert z_hi**2 / (4 * mean_lo**3) < Q("0.95481752")**2
    print("Rational brackets verified for the positive root and multiplier.")


if __name__ == "__main__":
    main()
