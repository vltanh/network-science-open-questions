"""Finite checks for the multigraph and omission formulas. Run with Python 3.11 or later."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

import bonds as alg


def literal(n, edges):
    """Distinct nonempty cuts as bit vectors, then inclusion-minimal ones."""
    flags = list(edges)
    cuts = {0}
    for i in range(n):
        star = sum(1 << j for j, e in enumerate(flags) if i in e)
        cuts.update(c ^ star for c in tuple(cuts))
    connected = len(cuts) == 1 << (n - 1)
    minimal = []
    cuts.remove(0)
    for c in sorted(cuts, key=int.bit_count):
        if all((c & s) != s for s in minimal):
            minimal.append(c)
    return len(minimal), connected


def inspect(d, result, connected=False, direct=True):
    value, edges = result
    rows = [0] * len(d)
    for (i, j), w in edges.items():
        assert 0 <= i < j < len(d) and w > 0 and type(w) is int
        rows[i] += w
        rows[j] += w
    assert tuple(rows) == tuple(d), (d, rows, result)
    if direct:
        count, con = literal(len(d), edges)
        assert value == count and (not connected or con), (d, result, count, con)
    assert alg.bonds(len(d), edges) == value, (d, result)
    return value


def realize(stubs, i=0):
    """Fill successive upper-triangular rows for specified demands."""
    n = len(stubs)
    if i + 1 == n:
        if not stubs[i]:
            yield {}
        return
    for row in product(*(range(min(stubs[i], x) + 1) for x in stubs[i+1:])):
        if sum(row) != stubs[i]:
            continue
        updated = list(stubs)
        edges = {}
        for j, x in enumerate(row, start=i + 1):
            if x:
                edges[i, j] = x
                updated[j] -= x
        for remaining in realize(updated, i + 1):
            yield edges | remaining


def exhaust():
    for n, highest in ((2, 8), (3, 8), (4, 6), (5, 4), (6, 3)):
        for d in combinations_with_replacement(range(1, highest + 1), n):
            if sum(d) % 2:
                continue
            rows = []
            for graph in realize(d):
                count, con = literal(n, graph)
                assert count == alg.bonds(n, graph), (d, graph, count)
                rows.append((count, con, len(graph)))
            if rows:
                assert min(v for v, _, _ in rows) == min(s for _, _, s in rows)
            for connected in (False, True):
                expected = [v for v, con, _ in rows if not connected or con]
                for high in (False, True):
                    answer = alg.optimum(d, high, connected)
                    if not expected:
                        assert answer is None, (d, answer)
                    else:
                        assert inspect(d, answer, connected) == (max if high else min)(expected), (
                            d, connected, high, answer, min(expected), max(expected))


def components_table():
    known = {}
    for name, (n, graph, charge, excess) in alg.TABLE.items():
        profile = tuple(sorted(Counter(i for e in graph for i in e).values()))
        known[profile] = name, charge, excess
    seen = set()
    for n in range(3, 8):
        pairs = list(combinations(range(n), 2))
        for count in range(n - 1, min(len(pairs), (3 * n) // 2) + 1):
            for graph in combinations(pairs, count):
                degrees = [0] * n
                for x, y in graph:
                    degrees[x] += 1
                    degrees[y] += 1
                    if degrees[x] > 3 or degrees[y] > 3:
                        break
                else:
                    if not min(degrees) or n == count == 3:
                        continue
                    adj = alg.masks(n, graph)
                    triples = sum((adj[x] & adj[y]).bit_count() for x, y in graph) // 3
                    w = sum(comb(x, 2) for x in degrees) - 3 * triples
                    g = degrees.count(3)
                    if 2 * w + g + 3 * bool(g) > 11:
                        continue
                    if len(list(alg.parts(range(n), graph))) != 1:
                        continue
                    absent = set(pairs).difference(graph)
                    missed = Counter()
                    for j in range(2, n + 1):
                        for sub in combinations(range(n), j):
                            induced = [e for e in absent if e[0] in sub and e[1] in sub]
                            if len(list(alg.parts(sub, induced))) > 1:
                                missed[j] += 1
                    charge = 2 * w + 3 * missed[4] + g
                    if charge > 11:
                        continue
                    if n > 4 and count == n - 1 and max(degrees) == 2:
                        assert missed.total() == 2 * n - 3
                        continue
                    profile = tuple(sorted(degrees))
                    name, cost, extra = known[profile]
                    assert cost == charge and extra == missed.total() - count
                    seen.add(name)
    assert seen == set(alg.TABLE)


def dense_direct():
    # A support missing t pairs loses at least t potential bonds at this order.
    # Enumerate every omission with t at most the proposed deficit.
    n = 9
    full = set(combinations(range(n), 2))
    for d in ([6, 6, 6] + [8] * 6, [7] * 8 + [8], [6, 7, 7] + [8] * 6,
              [8] * 8 + [14], [6] + [8] * 8, [5] + [9] + [8] * 7):
        result = alg.optimum(d, True)
        answer = inspect(d, result)
        threshold = (1 << (n - 1)) - 1 - answer
        if threshold > 5:
            continue
        best = 0
        for t in range(threshold + 1):
            half = sum(d) // 2 - len(full) + t
            if half < 0:
                continue
            for omitted in combinations(sorted(full), t):
                left = [x - n + 1 for x in d]
                for x, y in omitted:
                    left[x] += 1
                    left[y] += 1
                if min(left) < 0 or max(left) > half:
                    continue
                best = max(best, alg.bonds(n, full.difference(omitted)))
        assert best == answer, (d, best, answer)


def dense():
    samples = list(combinations_with_replacement(range(6, 12), 9))
    for d in samples:
        if not alg.valid(d):
            continue
        n = len(d)
        h, a, b = alg.parameters(d)
        if a > n - 1:
            continue
        answer = min(alg.menu(d), default=None)
        assert answer, (d, h, a, b)
        loss, names, triangles, pairs = answer
        assert 0 <= 3 * loss - 3 * a - b <= 11
        value = (1 << (n - 1)) - 1 - loss
        edges = alg.complete(d, alg.combine(names, triangles, pairs))
        assert inspect(d, (value, edges), True, False) == alg.maximum(d)
    for n in range(9, 30):
        d = [n - 3] * 4 + [n - 1] * (n - 4)
        assert inspect(d, alg.optimum(d, True), True, n <= 10) == (1 << (n - 1)) - 8
        if n % 3 == 2:
            d = [n - 3] * (n - 1) + [n - 1]
            _, a, b = alg.parameters(d)
            value = inspect(d, alg.optimum(d, True), True, n <= 11)
            assert 3 * ((1 << (n - 1)) - 1 - value) - 3 * a - b == 11
    for sizes in ([2, 3, 4], [1, 1, 2, 4], [1, 1, 4, 6], [3, 4, 5], [2, 3, 5]):
        n = sum(sizes)
        d = [n - size for size in sizes for _ in range(size)]
        if sizes[:2] == [1, 1]:
            d[0] += 10 ** 120
            d[1] += 10 ** 120
        value = inspect(d, alg.optimum(d, True))
        assert value == (1 << (n - 1)) - 1 - sum((1 << p) - p - 1 for p in sizes)
    for p, q in product(range(2, 7), repeat=2):
        n = p * q
        d = [n - p] * n
        value = inspect(d, alg.optimum(d, True), True, n <= 10)
        assert value == (1 << (n - 1)) - 1 - q * ((1 << p) - p - 1) + (q == 2)


def tree_and_hub():
    for j in range(2, 9):
        d = [2] * (2 * j) + [2 * j]
        assert inspect(d, alg.optimum(d, True), True, j <= 5) == 2 * j + comb(j + 1, 2)
    for r in range(3, 9):
        for q in range((r + 2) // 2, r + 1):
            w = max(2, r + 1 - q)
            d = [2] * (r + 3) + [q, w]
            d.append(sum(d) - 2 * r)
            expected = len(d) - 3 + (1 << (r - 1)) + (1 << (q - 1)) + (1 << (r - q))
            assert inspect(d, alg.optimum(d, True), True, r <= 4) == expected
    for d in ([1, 1, 1, 2, 3, 4, 6], [2, 2, 2, 3, 3, 4, 10], [1, 2, 2, 2, 2, 3, 6]):
        values = []
        for graph in realize(d):
            val, con = literal(len(d), graph)
            values.append((val, con))
        for c in (False, True):
            assert inspect(d, alg.optimum(d, True, c), c) == max(
                val for val, con in values if con or not c)


def large_weights():
    rng = Random(1962)
    for _ in range(50):
        n = rng.randrange(3, 10)
        d = [0] * n
        for i, j in combinations(range(n), 2):
            w = rng.randrange(2 ** 100, 2 ** 101)
            d[i] += w
            d[j] += w
        for con in (False, True):
            inspect(d, alg.optimum(d, connected=con), con)
        assert inspect(d, alg.optimum(d, True)) == (1 << (n - 1)) - 1
    for n in range(4, 15):
        for w in (2, 3, 6, 10 ** 60):
            d = [w] * n
            if alg.valid(d):
                inspect(d, alg.optimum(d, connected=True), True, n <= 11)


if __name__ == "__main__":
    exhaust()
    components_table()
    dense_direct()
    dense()
    tree_and_hub()
    large_weights()
    print("Bond extrema, witnesses and omission checks passed.")
