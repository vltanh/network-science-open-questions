"""Exact finite checks of the exclusion rules on a star. Run with Python 3."""

from collections import Counter
from itertools import combinations


def matrix(n, r, uniform):
    """Return the integer matrix r D P, enumerating the attempted moves."""
    neighbors = [range(1, n)] + [(0,)] * (n - 1)
    states = list(map(frozenset, combinations(range(n), r)))
    index = {s: i for i, s in enumerate(states)}
    D = r * (n - 1) if uniform else n + r - 2
    rows = []
    for s in states:
        denom = sum(len(neighbors[x]) for x in s)
        row = Counter()
        for x in s:
            d = r * len(neighbors[x]) if uniform else denom
            weight, rem = divmod(r * D, d)
            assert rem == 0
            for y in neighbors[x]:
                dest = s if y in s else (s - {x}) | {y}
                row[index[dest]] += weight
        assert sum(row.values()) == r * D
        rows.append(row)
    mass = [D if 0 in s else r for s in states]
    for i, row in enumerate(rows):
        for j, a in row.items():
            assert mass[i] * a == mass[j] * rows[j][i]
    return D, rows


def characteristic(rows):
    """Newton identities from integer traces, coefficients in descending order."""
    n = len(rows)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    coeff = [1]
    traces = []
    for k in range(1, n + 1):
        product = []
        for row in rows:
            dest = [0] * n
            for j, a in row.items():
                for i, x in enumerate(power[j]):
                    dest[i] += a * x
            product.append(dest)
        power = product
        traces.insert(0, sum(power[i][i] for i in range(n)))
        c, rem = divmod(-sum(a * b for a, b in zip(coeff, traces)), k)
        assert rem == 0
        coeff.append(c)
    return coeff


def strip(poly, divisor):
    """Strip repeated copies of a monic factor and return the quotient and count."""
    d = len(divisor) - 1
    copies = 0
    while len(poly) > d:
        q = poly.copy()
        for i in range(len(q) - d):
            for j in range(1, d + 1):
                q[i + j] -= q[i] * divisor[j]
        if any(q[-d:]):
            break
        poly = q[:-d]
        copies += 1
    return poly, copies


def check(n, r, uniform):
    D, rows = matrix(n, r, uniform)
    p = characteristic(rows)
    l = n - r
    scale = r * D
    a = r * (D - l)
    # x = scale * beta. Each positive j gives one positive root,
    # increasing in j, and one negative root.
    present = []
    for j in range(r * l, 0, -1):
        p, count = strip(p, [1, -a, -scale * j])
        present.extend([j] * count)
    p, holds = strip(p, [1, -a])
    p, _ = strip(p, [1, 0])
    assert p == [1] and present[0] == r * l
    assert present[1:] or holds
    second = present[1] if len(present) > 1 else 0
    assert second == (r - 1) * (l - 1)

    # Q(1 - 1/t) multiplied by t^2. The other root is nonpositive.
    def test(t):
        return (n - 1) * t**2 - r * (D + l) * t + r * D

    upper = r**2 if uniform else 2 * r - 1
    lower = r * (r + 1) if uniform else 2 * r
    assert test(lower) > 0 >= test(upper)
    assert (test(upper) == 0) == (l == 1)


if __name__ == "__main__":
    for n in range(3, 9):
        for r in range(2, n):
            for choice in (False, True):
                check(n, r, choice)
    print("Exact transition matrices, characteristic polynomials and gap bounds passed.")
