"""Exact finite checks for budgeted flow, signed chain replacement and sharing."""

from fractions import Fraction as Q
from itertools import product
from math import prod

# Vertices 0, 4 and 5 are terminal leaves. The other vertices are 1, 2, 3.
# An edge lists tail, head, forward and backward capacity, cost (zero means
# protected here), and the right and left dual faces in a fixed embedding.
PLANE = (
    (0, 1, 5, 0, 0, 0, 0),
    (1, 2, 4, 0, 3, 0, 1),
    (1, 3, 3, 3, 2, 1, 0),
    (2, 3, 2, 0, 2, 0, 1),
    (2, 4, 4, 0, 0, 0, 0),
    (3, 5, 5, 0, 0, 0, 0),
)
# A dipole with three parallel edges and the same cyclic order at both
# endpoints has one face on the torus. Subdivide its last edge at 3.
TORUS = (
    (0, 1, 6, 0, 0, 0, 0),
    (1, 2, 3, 0, 2, 0, 0),
    (1, 3, 4, 4, 3, 0, 0),
    (2, 3, 2, 2, 1, 0, 0),
    (2, 4, 4, 0, 0, 0, 0),
    (3, 5, 3, 0, 0, 0, 0),
    (1, 2, 1, 0, 2, 0, 0),
)
# Tree paths to terminals, followed by supplemental fundamental cycles.
TESTS = {
    PLANE: ((1, 1, 0, 0, 1, 0), (1, 0, 1, 0, 0, 1)),
    TORUS: ((1, 1, 0, 0, 1, 0, 0), (1, 0, 1, 0, 0, 1, 0),
            (0, 1, -1, 1, 0, 0, 0), (0, 1, 0, 0, 0, 0, -1)),
}


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def bill(edge, jump, paid):
    _, _, a, b, d, _, _ = edge
    nominal = a*max(jump, 0) + b*max(-jump, 0)
    return nominal * (1 - Q(paid, d) if d else 1)


def gradient(edges, p):
    return tuple(p[v] - p[u] for u, v, *_ in edges)


def full_bill(edges, x, spent):
    return sum(bill(e, j, z) for e, j, z in zip(edges, x, spent, strict=True))


def cheapest(edges, spent, weights):
    def evaluate(inside):
        p = (0, *inside, *weights)
        x = gradient(edges, p)
        return full_bill(edges, x, spent), sum(j != 0 for j in x), x

    return min(map(evaluate, product({0, *weights}, repeat=3)))


def residual_ranks(edges, spent):
    # Enumerate binary cuts directly. At an unselected sink use the
    # low side to avoid imposing extra inflow cost on its final arc.
    return tuple(min(full_bill(edges, gradient(edges, (0, *p, *mask)), spent)
                     for p in product((0, 1), repeat=3))
                 for mask in ((1, 0), (0, 1), (1, 1)))


def scalar(ranks, prices):
    a, b, total = ranks
    x, y = prices
    return total*min(x, y) + max(x-y, 0)*a + max(y-x, 0)*b


def sharing(ranks, normalizers):
    a, b, total = ranks
    x, y = normalizers
    minimum = min(a/x, b/y, total/(x+y))
    if minimum == a/x:
        return minimum, (total-a)/y
    if minimum == b/y:
        return minimum, (total-b)/x
    return minimum, minimum


def signed_arcs(edges):
    for e, edge in enumerate(edges):
        u, v = edge[-2:]
        yield u, v, e, 1
        yield v, u, e, -1


def chains(edges, x):
    tests = TESTS[edges]
    support = {e: (u, v, sign) for u, v, e, sign in signed_arcs(edges) if x[e]*sign > 0}
    assert all(sum((int(v == i)-int(u == i))*abs(x[e])
                   for e, (u, v, _) in support.items()) == 0 for i in (0, 1))
    deg = {i: sum((v == i)+(u == i) for u, v, _ in support.values()) for i in (0, 1)}
    result = []
    while support:
        start = next((u for u, _, _ in support.values() if deg[u] != 2),
                     next(iter(support.values()))[0])
        u = start
        path = []
        while True:
            e = next(e for e, (a, _, _) in support.items() if a == u)
            _, u, sign = support.pop(e)
            path.append((e, sign))
            if deg[u] != 2 or u == start:
                break
        assert len({abs(x[e]) for e, _ in path}) == 1
        counts = tuple(sum(row[e]*sign for e, sign in path) for row in tests)
        result.append((start, u, abs(x[path[0][0]]), len(path), counts))
    assert len(result) <= 3*len(tests)
    return result


def options(edge, jump, limit, delta, binary):
    d = edge[4]
    if delta is None:
        for paid in range(min(limit, d)+1):
            if not binary or paid in (0, d):
                yield paid, bill(edge, jump, paid), paid
        return
    nominal = bill(edge, jump, 0)
    for j in range(limit+1):
        if nominal <= j*delta:
            yield j, Q(0), Q(0)
            return
        if d:
            price = Q(d) if binary else d*(1-j*delta/nominal)
            yield j, price, price


def relax(table, state, value, trace):
    if state not in table or value < table[state][0]:
        table[state] = (value, trace)


def search(edges, template, budget, binary, target, delta=None):
    tests = TESTS[edges]
    limit = budget if delta is None else 7*len(edges)
    best = {0: (Q(0), ())}
    for start, end, value, length, goal in template:
        table = {(start, (0,)*len(tests), 0): (Q(0), ())}
        for _ in range(length):
            out = {}
            for (u, counts, cost), (old, trace) in table.items():
                for i, v, e, sign in signed_arcs(edges):
                    if i != u:
                        continue
                    nxt = tuple(x + row[e]*sign for x, row in zip(counts, tests, strict=True))
                    jump = sign*value
                    for j, extra, spent in options(edges[e], jump, limit-cost, delta, binary):
                        relax(out, (v, nxt, cost+j), old+extra, trace+((e, jump, spent),))
            table = out
        merged = {}
        for (v, counts, cost), (charge, path) in table.items():
            if (v, counts) != (end, goal):
                continue
            for used, (previous, paths) in best.items():
                if cost+used <= limit:
                    relax(merged, cost+used, charge+previous, paths+path)
        best = merged
    if delta is None:
        bound, steps = min(best.values())
    else:
        units = min(j for j, (spent, _) in best.items() if spent <= budget)
        bound, steps = delta*units, best[units][1]
    check_witness(edges, budget, steps, target, bound)
    return bound


def check_witness(edges, budget, steps, target, bound):
    x = [Q(0)]*len(edges)
    y = [Q(0)]*len(edges)
    for e, jump, spent in steps:
        x[e] += jump
        y[e] = min(edges[e][4], y[e]+spent)
    assert sum(y) <= budget
    assert tuple(dot(row, x) for row in TESTS[edges]) == target
    p = (0, x[0], x[0]+x[1], x[0]+x[2], *target[:2])
    assert gradient(edges, p) == tuple(x)
    occurrence_bill = sum(bill(edges[e], jump, spent) for e, jump, spent in steps)
    assert full_bill(edges, x, y) <= occurrence_bill <= bound
    assert scalar(residual_ranks(edges, y), target[:2]) <= bound


def run(edges, binary):
    digits = (100000, 1)
    normalizers = (2, 3)
    d = [e[4] for e in edges]
    assert digits[0]-1 > prod(v for v in d if v)*50*sum(normalizers)**2
    choices = [[0, v] if v and binary else range(v+1) for v in d]
    scores = {}
    for z in product(*choices):
        a, b, total = ranks = residual_ranks(edges, z)
        priority = (a, total-a)
        rates = sharing(ranks, normalizers)
        assert dot(priority, digits) == scalar(ranks, digits)
        # Ordered partitions in both singleton orders and with a single tie.
        x, y = normalizers
        common = Q(sum(digits), x+y)
        prices = ((Q(digits[0], x), Q(1, y)), (Q(1, x), Q(digits[0], y)),
                  (common, common))
        assert dot(rates, digits) == min(scalar(ranks, p) for p in prices)
        val, count, field = cheapest(edges, z, (3, 1))
        assert val == scalar(ranks, (3, 1))
        scores[z] = priority, rates, (val, count, field)
    half_grid = []
    if not binary:
        for v in product(*(range(2*cap+1) for cap in d)):
            z = tuple(Q(j, 2) for j in v)
            a, _, total = ranks = residual_ranks(edges, z)
            half_grid.append((sum(z), (a, total-a), sharing(ranks, normalizers)))
    for budget in range(sum(d)+1):
        entries = [r for z, r in scores.items() if sum(z) <= budget]
        for idx in (0, 1):
            if half_grid:
                assert min(row[idx] for row in entries) == min(
                    row[1+idx] for row in half_grid if row[0] <= budget)
            assert min(row[idx] for row in entries) == min(
                entries, key=lambda row: dot(row[idx], digits))[idx]
        val, _, field = min(row[2] for row in entries)
        walks = chains(edges, field)
        target = (3, 1)+(0,)*(len(TESTS[edges])-2)
        assert search(edges, walks, budget, binary, target) == val
        scaled = search(edges, walks, budget, binary, target, val/(3*len(edges)))
        assert val <= scaled <= Q(4, 3)*val


if __name__ == "__main__":
    for network, indivisible in product((PLANE, TORUS), (False, True)):
        run(network, indivisible)
    # Add opposite traversals with different spends to a protected cut.
    extra = ((2, 4, 2), (2, -4, 1))
    base = ((4, 3, 0), (5, 1, 0))
    check_witness(PLANE, 3, base+extra, (3, 1), 23)
    print("Priority, sharing, cut, walk, overlap and scaling checks passed.")
