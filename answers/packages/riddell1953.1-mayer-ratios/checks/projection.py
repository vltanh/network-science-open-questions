"""Project the separated intervals onto weighted sites and count real zeros."""

from fractions import Fraction as F
from itertools import combinations
from math import prod


def gap(d):
    if d < 1:
        return F(0)
    return F(1, 2) if d < 2 else F(1)


def polynomial():
    sites = [F(k, 4) for k in (-5, -2, 0, 4, 6, 9)]
    weights = (8, 32, 8, 8, 32, 8)
    u = F(1, 64)
    labels = range(len(sites))
    left = [(1 + u) * x for x in sites]
    widths = [u**2 * b for b in weights]
    assert max(widths) < 1
    for i, j in combinations(labels, 2):
        lo = left[j] - left[i] - widths[i]
        hi = left[j] - left[i] + widths[j]
        assert 0 < lo and gap(lo) == gap(hi) == gap(sites[j] - sites[i])
    return [
        sum(
            prod(weights[i] for i in subset)
            * prod(gap(sites[j] - sites[i]) for i, j in combinations(subset, 2))
            for subset in combinations(labels, n)
        )
        for n in range(len(sites) + 1)
    ]


def trim(row):
    while row and row[-1] == 0:
        row.pop()
    return row


def negative_remainder(p, q):
    r = p[:]
    while len(r) >= len(q):
        d = len(r) - len(q)
        a = r[-1] / q[-1]
        for i, c in enumerate(q):
            r[i + d] -= a * c
        trim(r)
    return [-x for x in r]


def changes(signs):
    return sum(a * b < 0 for a, b in zip(signs, signs[1:]))


def verify():
    p = trim([F(x) for x in polynomial()])
    assert p == [1, 96, 2080, 1792, 512]
    assert sum(c * F(-1, 32) ** j for j, c in enumerate(p)) == F(-47, 2048)
    chain = [p, [j * p[j] for j in range(1, len(p))]]
    while len(chain[-1]) > 1:
        chain.append(negative_remainder(*chain[-2:]))
    assert len(chain[-1]) == 1
    plus = [r[-1] for r in chain]
    minus = [r[-1] * (-1) ** (len(r) - 1) for r in chain]
    assert changes(minus) - changes(plus) == 2
    print("The interval and site polynomials agree and have a nonreal pair.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    verify()
