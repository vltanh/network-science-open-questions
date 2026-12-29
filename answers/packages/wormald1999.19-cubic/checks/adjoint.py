"""Construct and verify the cubic adjoint inequalities using integer arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from pathlib import Path
import re


CUTOFF = 256
ORDER = 10
MULTIPLIER = 14_224_896_000
EDGES = frozenset(combinations(range(4), 2))


def shape(edges):
    return len(edges), len({x for pair in edges for x in pair})


TOP = shape(EDGES)


def lattice():
    """Count extensions of every subset and check that they depend only on its shape."""
    counts = Counter()
    parents = {}
    for size in range(len(EDGES) + 1):
        for subset in combinations(sorted(EDGES), size):
            u = frozenset(subset)
            c = shape(u)
            counts[c] += 1
            extensions = Counter(shape(u | {p}) for p in EDGES - u)
            assert parents.setdefault(c, extensions) == extensions
    return counts, parents


def add(*terms):
    """Linear combination of dense polynomials in increasing degree."""
    result = [0] * max((len(p) for _, p in terms), default=1)
    for coefficient, p in terms:
        for i, x in enumerate(p):
            result[i] += coefficient * x
    return result


def multiply(p, q):
    result = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            result[i + j] += x * y
    return result


def translate(p):
    return [sum(x * comb(i, k) for i, x in enumerate(p) if i >= k) for k in range(len(p))]


def count(c, j):
    e, a = c
    return j * (2 * j - 1) + 2 * a * j + e


def diagonal(c):
    """Coefficients of D_U(CUTOFF + 1 + x)."""
    j = CUTOFF + 1
    return [count(c, j), 4 * j - 1 + 2 * c[1], 2]


def residual(c, p, source):
    near = add((1, multiply(diagonal(c), p)), (-1, source))
    far = multiply(diagonal(TOP), translate(p))
    return add((1, multiply([CUTOFF + ORDER + 1, 1], near)),
               (-1, multiply([CUTOFF + 1, 1], far)))


def coefficients(parents, upper):
    """Kill terms of degree at least three, then choose a one-sided constant term."""
    polys = {}
    for c in sorted(parents, reverse=True):
        e, a = c
        source = add(*((n, polys[d]) for d, n in parents[c].items()))
        if c == TOP:
            p = [MULTIPLIER]
            for i in range(1, ORDER + 1):
                p = multiply(p, [CUTOFF + i, 1])
            assert not any(residual(c, p, source))
        else:
            p = [0] * (ORDER - 6 + e + 1)
            for k in reversed(range(1, len(p))):
                step = 2 * (ORDER + a - 4 - k)
                quotient, remainder = divmod(-residual(c, p, source)[k + 2], step)
                assert step > 0 and remainder == 0
                p[k] = quotient
            rest = residual(c, p, source)
            unit = residual(c, [1], [0])
            assert not any(rest[3:]) and not any(unit[3:]) and min(unit[:3]) > 0
            if upper:
                p[0] = max(-(x // y) for x, y in zip(rest, unit[:3]))
            else:
                p[0] = min(-x // y for x, y in zip(rest, unit[:3]))
        r = residual(c, p, source)
        assert min(p) > 0 and len(p) == 5 + e
        assert (min(r) >= 0 if upper else max(r) <= 0)
        polys[c] = p
    return polys


def compare_lean(polys, upper):
    """Compare the constructed lists against the coefficients checked by the Lean kernel."""
    path = Path(__file__).resolve().parents[1] / "lean/LateClique/NumericCertificate.lean"
    body = path.read_text().split("def cert (up : Bool)", 1)[1].split("lemma degree_check", 1)[0]
    body = re.sub(r"if up then (\d+) else (\d+)", r"\1" if upper else r"\2", body)
    rows = re.findall(r"\((\d+)\)\s*::\s*\[([\d,\s]+)\]", body)
    parsed = [[int(head), *map(int, tail.split(","))] for head, tail in rows]
    assert parsed == [polys[c] for c in sorted(polys)]


def direct():
    """Evaluate the original forward recurrence exactly, without grouping the missing sets."""
    p = {frozenset(u): Fraction(1) for k in range(len(EDGES) + 1)
         for u in combinations(sorted(EDGES), k)}
    for j in range(1, CUTOFF + 1):
        b = comb(2 * j, 2)
        for u in p:
            children = sum(p[u - {edge}] for edge in u)
            active = len({v for edge in u for v in edge})
            p[u] = (b * p[u] + children) / (b + 2 * j * active + len(u))
    return p


def backward(counts, parents, upper, w, horizon):
    """Tally the terminal coefficients after rounding in the adjoint recursion."""
    for j in range(horizon, 0, -1):
        for c in sorted(parents, reverse=True):
            if c == TOP:
                continue
            numerator = count(TOP, j) * w[c] + sum(n * w[d] for d, n in parents[c].items())
            w[c] = numerator // count(c, j) + int(upper)
    return sum(w[c] * counts[c] for c in w)


def endpoint(counts, parents, upper, probabilities):
    polys = coefficients(parents, upper)
    compare_lean(polys, upper)
    w = {c: p[0] for c, p in polys.items()}
    total = backward(counts, parents, upper, w, CUTOFF)
    assert w[TOP] == 21257100500638666378737460838400000
    assert total == (98726371350047786344736346490576733 if upper else
                     98726371350042031755682386207869427)
    bound = Fraction(16 * total, w[TOP])
    weighted = sum(polys[shape(u)][0] * p for u, p in probabilities.items())
    exact = 2 * prod(2 * CUTOFF + i for i in range(1, 5)) * weighted / (3 * w[TOP])
    assert (exact <= bound if upper else bound <= exact)
    return bound


def main():
    counts, parents = lattice()
    p = direct()
    lo = endpoint(counts, parents, False, p)
    hi = endpoint(counts, parents, True, p)
    assert Fraction("74.310320052973") < lo <= hi < Fraction("74.310320052978")
    print(f"Cubic constant in [{lo}, {hi}]")
    for j, a, b in [(0, 10**12, 10**12),
                    (2, 2153259207912, 2153259208226),
                    (3, 2496577408821, 2496577409472)]:
        for up, expected in ((False, a), (True, b)):
            w = {c: 10**12 if c == TOP else 0 for c in counts}
            assert backward(counts, parents, up, w, j) == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
