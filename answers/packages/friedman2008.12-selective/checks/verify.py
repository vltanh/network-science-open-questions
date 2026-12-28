"""Exact finite tests for selective block moments. Python 3, standard library."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import comb, factorial, prod

D = 4
Q0 = D - 1


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in zip(*b))
                 for row in a)


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def power(a, k):
    z = tuple(tuple(int(i == j) for j in range(len(a))) for i in range(len(a)))
    for _ in range(k):
        z = mul(z, a)
    return z


@cache
def subcritical(edges, q=Q0):
    """Solve (q I - H²) x = 1. Positivity is equivalent to rho(H) < sqrt(q)."""
    darts = tuple(d for x, y in edges for d in ((x, y), (y, x)))
    h = tuple(tuple(int(y == z and j != (i ^ 1)) for j, (z, _) in enumerate(darts))
              for i, (_, y) in enumerate(darts))
    a = [[Q(q * (i == j) - v) for j, v in enumerate(row)] + [Q(1)]
         for i, row in enumerate(mul(h, h))]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return False
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [v / a[i][i] for v in a[i]]
        for j in range(len(a)):
            if j != i and a[j][i]:
                a[j] = [v - a[j][i] * w for v, w in zip(a[j], a[i])]
    return all(row[-1] > 0 for row in a)


def good(arcs, width):
    """Each arc stores its edge identity and its two endpoints."""
    for start in range(len(arcs)):
        visited = {e: xy for e, xy in arcs[start:start + width]}
        if not subcritical(tuple(sorted(visited.values()))):
            return False
    return True


def generators(ps):
    moves = {}
    for g, perm in enumerate(ps):
        for u, v in enumerate(perm):
            edge = (g, u), tuple(sorted((u, v)))
            moves[u, 2 * g] = v, edge
            moves[v, 2 * g + 1] = u, edge
    return moves


def paths(moves, x, k, last=-1):
    if k == 0:
        yield (x,), (), ()
        return
    for c in range(D):
        if (c ^ 1) == last:
            continue
        y, edge = moves[x, c]
        for vs, cs, es in paths(moves, y, k - 1, c):
            yield (x,) + vs, (c,) + cs, (edge,) + es


def mat(paths_by_start):
    return tuple(tuple(sum(vs[-1] == y for vs, _, _ in paths_by_start[x])
                       for y in range(len(paths_by_start)))
                 for x in range(len(paths_by_start)))


def folded(vs, cs):
    lab = {}
    ids = tuple(lab.setdefault(x, len(lab)) for x in vs)
    return ids, cs


def weight(n, key):
    ids, cs = key
    v = len(set(ids))
    images = [set() for _ in range(D // 2)]
    for j, c in enumerate(cs):
        images[c // 2].add(ids[j + (c % 2)])
    return Q(factorial(n), factorial(n - v)) / prod(
        Q(factorial(n), factorial(n - len(s))) for s in images)


def joined(table, x, lengths):
    if not lengths:
        yield (x,), (), ()
        return
    for vs, cs, es in table[lengths[0]][x]:
        for tail, rest, arcs in joined(table, vs[-1], lengths[1:]):
            yield vs[:-1] + tail, cs + rest, es + arcs


def shift(p, k):
    return {k + i: comb(p, i) * (-Q0)**(p-i) for i in range(p+1)}


def trial(n, width, p, m):
    weights = shift(p, 1)
    patterns = Counter()
    totals = Counter()
    for ps in product(permutations(range(n)), repeat=D // 2):
        moves = generators(ps)
        full = {k: [[*paths(moves, x, k)] for x in range(n)] for k in weights}
        table = {k: [[a for a in row if good(a[2], width)] for row in rows]
                 for k, rows in full.items()}
        s = {k: mat(rows) for k, rows in table.items()}
        for a in s.values():
            assert a == tuple(zip(*a))
        if p == 2:
            a = mat(full[1])
            for k in (2, 3):
                t = mul(a, mat(full[k-1]))
                b = power(a, 0) if k == 2 else a
                assert mat(full[k]) == tuple(
                    tuple(t[i][j] - (D if k == 2 else Q0) * b[i][j] for j in range(n))
                    for i in range(n))
        f = tuple(tuple(sum(w * s[k][i][j] for k, w in weights.items())
                        for j in range(n)) for i in range(n))
        total = trace(power(f, m))
        assert total >= 0
        raw = Counter()
        rhs = 0
        for lengths in product(weights, repeat=m):
            factor = prod(weights[k] for k in lengths)
            z = power(f, 0)
            for k in lengths:
                z = mul(z, s[k])
            count = Counter()
            for x in range(n):
                for vs, cs, es in joined(table, x, lengths):
                    if vs[-1] != x:
                        continue
                    # No wrap test at the root.
                    if any((i ^ 1) == j for i, j in zip(cs, cs[1:])):
                        kind = "reversal"
                    elif not good(es, width):
                        kind = "window"
                    else:
                        kind = "selective"
                    count[kind] += 1
                    if m == 2:
                        patterns[lengths, kind, folded(vs, cs)] += 1
            assert sum(count.values()) == trace(z)
            k = sum(lengths)
            if k not in raw:
                raw[k] = sum(vs[-1] == x and good(es, width) for x in range(n)
                             for vs, _, es in paths(moves, x, k))
            assert count["selective"] == raw[k]
            rhs += factor * (raw[k] + count["window"] + count["reversal"])
            totals.update(count)
        assert rhs == total
    for (_, _, key), actual in patterns.items():
        assert Q(actual, factorial(n)**(D // 2)) == weight(n, key)
    if width >= 2:
        assert all(totals[k] for k in ("window", "reversal", "selective"))


def chain_paths():
    """A long loop connected by a bridge to a triple edge."""
    signature = None
    for length in (5, 6, 10):
        vertices = [0] + list(range(3, 2+length)) + [0]
        chains = [[0, 1], [1, 2], [1, 2], [1, 2], vertices]
        words = {}
        for e, v in enumerate(chains):
            w = [((e, i), tuple(sorted((x, y))))
                 for i, (x, y) in enumerate(zip(v, v[1:]))]
            words[2*e] = (v[0], v[-1], w)
            words[2*e+1] = (v[-1], v[0], w[::-1])
        def visit(w, arcs):
            yield w, good(arcs, 4)
            if len(w) < 6:
                for i, (a, _, chain) in words.items():
                    if not w or (words[w[-1]][1] == a and w[-1] != (i ^ 1)):
                        yield from visit(w + (i,), arcs + chain)
        got = dict(visit((), []))
        if signature is None:
            signature = got
        assert got == signature
    assert not all(signature.values())


def cycles():
    """Check the degree-two formula, including the two darts at a loop."""
    for n in range(1, 7):
        hits = Counter()
        for perm in permutations(range(n)):
            for x in range(n):
                y = x
                for k in range(1, 9):
                    y = perm[y]
                    if y != x:
                        continue
                    for width in (1, 2, 4):
                        if width < k:
                            for length in range(k, 9, k):
                                hits[width, length] += 2
                    break
        for width, k in product((1, 2, 4), range(1, 9)):
            expected = 2 * sum(k % r == 0 for r in range(width + 1, n + 1))
            assert hits[width, k] == factorial(n) * expected


if __name__ == "__main__":
    cycles()
    assert subcritical(((0, 0),))
    assert not subcritical(((0, 0), (0, 0)))
    assert subcritical(((0, 1), (0, 1)))
    assert not subcritical(((0, 1),) * 3)
    assert not subcritical(((0, 1),) * 4, q=9)
    for n in (1, 2):
        trial(n, 3, 2, 2)
        trial(n, 2, 1, 4)
    trial(3, 3, 1, 2)
    trial(2, 1, 1, 2)
    chain_paths()
    print("Selective traces, seams, folded weights, powers and subdivision tests passed.")
