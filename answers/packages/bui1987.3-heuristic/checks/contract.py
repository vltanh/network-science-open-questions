"""Finite checks for the contraction discrepancy and local repair."""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import combinations, product
from math import factorial
from random import Random


def variance():
    # Integrate the polynomial part of beta_1 = 2-exp(-v/2)
    # l-1 times, with successive integration constants equal to one.
    with localcontext() as ctx:
        ctx.prec = 120
        v = -2 * Decimal(2).ln()
        total = Decimal(7) / 64
        for j in range(55):
            terms = sum((v**i / factorial(i) for i in range(j)), Decimal(0))
            extra = sum(((-v/2)**i / factorial(i) for i in range(j)), Decimal(0))
            beta = terms + 2*v**j / factorial(j) - (-2)**j * (2-extra)
            total += 3 * 2**j * (beta - Decimal(1)/4) / 16
        assert abs(total / 2 - Decimal(23)/640) < Decimal("1e-43")
        print("Tree covariance recurrence agrees with variance 23/640.")


def cubic(n, b, rng):
    def half(start):
        while True:
            ports = [x for x in range(start, start+n) for _ in range(3)]
            rng.shuffle(ports)
            marks = ports[:b]
            if len(set(marks)) < b:
                continue
            pairs = {tuple(sorted(e)) for e in zip(ports[b::2], ports[b+1::2])}
            if 2 * len(pairs) == 3*n-b and all(x != y for x, y in pairs):
                return list(sorted(pairs)), marks
    left, x = half(0)
    right, y = half(n)
    return left + right + list(zip(x, y))


def cut(edges, side):
    return sum((u in side) != (v in side) for u, v in edges)


def coarse(n, edges, rng):
    rng.shuffle(edges)
    free = set(range(2*n))
    matching = []
    for u, v in edges:
        if u in free and v in free:
            free.difference_update((u, v))
            matching.append({u, v})
    if len(matching) % 2:
        free.update(matching.pop())
    a = set(range(n))
    blocks = matching + [{v} for v in sorted(free)]
    lookup = {v: i for i, block in enumerate(blocks) for v in block}
    quotient = [(lookup[x], lookup[y]) for x, y in edges if lookup[x] != lookup[y]]
    q = abs(sum((1 if block <= a else -1 if not a & block else 0)
                for block in matching))
    side = min((set(ids) for ids in combinations(range(len(blocks)), len(blocks)//2)),
               key=lambda ids: cut(quotient, ids))
    x = set().union(*(blocks[i] for i in side))
    assert cut(quotient, side) == cut(edges, x)
    all_v = set(range(2*n))
    if len(x) < n:
        x = all_v - x
    target = min((a, all_v-a), key=lambda y: len(y ^ x))
    error = len(target ^ x)
    assert 2 * error >= q
    j = len(x) - n
    distances = [len((x-set(moved)) ^ target) for moved in combinations(x, j)]
    assert Fraction(sum(distances), len(distances)) == error + Fraction(j*(n-error), n+j)
    assert error <= Fraction(sum(distances), len(distances)) <= n
    return q


def exchange():
    rng = Random(1987)
    seen = set()
    for n, b in ((6, 0), (7, 1), (8, 2), (10, 4)):
        for _ in range(24):
            edges = cubic(n, b, rng)
            seen.add(coarse(n, edges, rng))
            side = set(rng.sample(range(2*n), n))
            first = cut(edges, side)
            gain = [2 * sum((x in side) != (y in side)
                            for x, y in edges if i in (x, y)) - 3
                    for i in range(2*n)]
            for i in side:
                for j in set(range(2*n)) - side:
                    e = tuple(sorted((i, j))) in edges
                    assert first-cut(edges, side ^ {i, j}) == gain[i] + gain[j] - 2*e
    assert min(seen) == 0 and max(seen) >= 2
    print("Exact quotient cuts, parity, random balance means and swap gains agree.")


def extremizers():
    for p in range(1, 80):
        # p degree-four pair clusters. One connector lies between each two.
        edges = [(i, p+i) for i in range(p-1)]
        edges += [(i+1, p+i) for i in range(p-1)]
        label = 2*p-1
        for i in range(p):
            for _ in range(4 - (i > 0) - (i+1 < p)):
                edges.append((i, label))
                label += 1
        assert label == 4*p+1 and len(edges) == 4*p
        assert all(sum(i in e for e in edges) == 4 for i in range(p))
        assert all(y >= p for _, y in edges)
        assert 4*(3*label + p - 2*len(edges)) == 5*label+7
    for r in range(70):
        for p in range(r+1):
            e = min(r, 4*p)
            assert 4*(3*r+p-2*e) >= 5*r
    print("The finite hub trees approach the sharp boundary ratio.")


def annealing():
    for a, j in product(range(3), (-3, -1, 1, 3)):
        up, down = (4*((a+s)**2 - a*a)-5*j for s in (1, -1))
        assert up and down
        assert (up < 0) == ((a == 0 and j > 0) or (a == 1 and j == 3))
        assert (down < 0) == ((a <= 1 and j > 0) or (a == 2 and j >= -1))
    print("The cold single-vertex gain table holds.")


if __name__ == "__main__":
    variance()
    exchange()
    extremizers()
    annealing()
