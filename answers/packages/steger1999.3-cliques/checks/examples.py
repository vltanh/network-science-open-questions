"""Exact profile, probability, rounding and connectivity checks using Python 3.11."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import exp, factorial, log, prod, sqrt
from pathlib import Path
from runpy import run_path


def endpoints():
    # The enclosing series and their rational tails are in the threshold project.
    script = Path(__file__).resolve().parents[2] / "kim2006.2-pointwise/checks/critical.py"
    score = run_path(str(script))["score_bounds"]
    lo, hi = Q("7.085552745"), Q("7.085552747")
    a, _, p, _ = score(lo)
    _, b, _, q = score(hi)
    assert p > 0 > q
    assert Q("2.3967104") < a < b < Q("2.3967105")
    c2_lo, c2_hi = lo**2 / (4*b**3), hi**2 / (4*a**3)
    assert Q("0.95481750")**2 < c2_lo < c2_hi < Q("0.95481752")**2
    assert Q("0.4944379") < c2_lo - 1/a < c2_hi - 1/b < Q("0.4944380")
    assert c2_hi - 1/b < Q(3, 4) < c2_lo
    c = sqrt(float((c2_lo+c2_hi)/2))
    for d in (9999, 10000, 999999, 1000000, 99999999, 100000000):
        t = round((d-0.75*log(d))**2 / (c*c*(d+1)))
        n = t*(d+1)
        assert n*d % 2 == 0 and t > d
        assert abs(d-c*sqrt(n)-0.75*log(d)) < 0.5
        for order in (n, n+1):
            x = c*sqrt(order)
            k = 2*round((x+0.75*log(x))/2)
            b = order//k
            assert order*k % 2 == 0 and b > k
            assert k+b*(k-1) < order
            assert abs(k-x-0.75*log(k)) < 1.01
    print("Root, mean and log coefficients enclosed by rationals. Rounding checks passed.")


def probability(edges, n, d):
    """Enumerate the remaining edge sets of a fixed target by exact recursion."""
    edges = frozenset(edges)
    pairs = set(combinations(range(n), 2))
    assert edges <= pairs and len(edges)*2 == n*d

    @cache
    def visit(live):
        if not live:
            return Q(1), Q(1)
        counts = Counter(x for e in live for x in e)
        ways = {e: counts[e[0]]*counts[e[1]] for e in pairs}
        q = len(live)
        allowed = sum(ways[e] for e in pairs - (edges - live))
        if all(not ways[e] for e in pairs-edges):
            assert allowed == sum(ways[e] for e in live)
            assert 2*allowed <= sum(x**3 for x in counts.values())
        path, density = Q(0), Q(0)
        for e in live:
            p, h = visit(live - {e})
            path += p*ways[e]/allowed
            density += h*Q(q*(2*q-1), allowed)
        return path, density/q

    p, density = visit(edges)
    assert p == density*Q(factorial(d)**n, prod(range(1, n*d, 2)))
    return p


def expanded(d, m, b):
    assert 2 <= d < m and b <= m and m*d % 2 == 0
    starts = [set() for _ in range(m)]
    for i in range(m):
        for j in range(1, d//2 + 1):
            starts[i].update(((i+j) % m, (i-j) % m))
        if d % 2:
            starts[i].add((i+m//2) % m)
    vertices = []
    edges = set()
    slot = {}
    for i, ns in enumerate(starts):
        block = list(range(len(vertices), len(vertices)+(d if i < b else 1)))
        edges.update(combinations(block, 2))
        vertices.extend(block)
        for k, j in enumerate(sorted(ns)):
            slot[i, j] = block[k if i < b else 0]
    edges.update((slot[i, j], slot[j, i]) for i, j in slot if i < j)
    n = m+b*(d-1)
    assert vertices == list(range(n))
    degrees = Counter(u for e in edges for u in e)
    assert all(degrees[u] == d for u in vertices)
    for cut in combinations(vertices, d-1):
        left = set(vertices) - set(cut)
        reached = {min(left)}
        for _ in range(n):
            reached.update(u for u, v in edges if u in left and v in reached)
            reached.update(v for u, v in edges if v in left and u in reached)
        assert reached == left
    return edges


def main():
    endpoints()
    for d, m, b in ((2, 3, 0), (2, 3, 3), (3, 4, 4), (3, 6, 5), (4, 5, 5), (5, 6, 2)):
        expanded(d, m, b)
    triangles = set(combinations(range(3), 2)) | set(combinations(range(3, 6), 2))
    p_tri = probability(triangles, 6, 2)
    p_cycle = probability(expanded(2, 3, 3), 6, 2)
    assert 0 < 10*p_tri + 60*p_cycle <= 1
    assert p_tri > p_cycle
    assert probability(expanded(3, 4, 0), 4, 3) == 1
    q = 100
    # A matching forming the terminal graph has w=q and v=1-1/(2q-1).
    w = q
    assert 2*exp(4)*w <= q*(2*q-1)
    assert 2*exp(log(4) + 4*(1-w/(q*(2*q-1))-0.75)) <= q*(2*q-1)/w
    print(f"One run on six vertices, A(2C3) = {p_tri}, A(C6) = {p_cycle}.")
    print("Exceptional-step and exhaustive vertex deletion checks passed.")


if __name__ == "__main__":
    main()
