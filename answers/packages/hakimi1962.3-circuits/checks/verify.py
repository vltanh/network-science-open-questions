"""Independent finite checks of the circuit rules. Run with assertions enabled."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod, factorial

import budget

from circuits import (
    assembly, balanced_cycle, cactus, circuits, first_excess, hub_extrema,
    integer_break, matrix, path_table, pool,
)


def connected(a, vertices):
    if not vertices:
        return True
    seen = {next(iter(vertices))}
    todo = list(seen)
    for u in todo:
        for v in vertices:
            if v not in seen and a[u][v]:
                todo.append(v)
                seen.add(v)
    return len(seen) == len(vertices)


def edge_sets(n, edges):
    """A circuit is a nonempty connected 2-regular edge subset."""
    result = 0
    for size in range(2, min(n, len(edges))+1):
        for selected in combinations(edges, size):
            degrees = Counter(x for e in selected for x in e)
            if len(degrees) == size and max(degrees.values()) == 2:
                result += connected(matrix(n, selected), degrees)
    return result


@lru_cache(maxsize=None)
def supports(n):
    words = []
    for k in range(3, n+1):
        for s in combinations(range(n), k):
            for middle in permutations(s[1:]):
                if middle[0] < middle[-1]:
                    seq = (s[0],) + middle + (s[0],)
                    words.append(tuple(zip(seq, seq[1:])))
    return words


def support_count(a):
    n = len(a)
    digons = sum(comb(a[x][y], 2) for x, y in combinations(range(n), 2))
    return digons + sum(prod(a[x][y] for x, y in c) for c in supports(n))


def is_bundled_path(a, x, y):
    seen = set()
    at = x
    weights = []
    while at != y:
        seen.add(at)
        options = [(i, w) for i, w in enumerate(a[at]) if w and i not in seen]
        if len(options) != 1:
            return None
        at, q = options[0]
        weights.append(q)
    if sum(weights)*2 != sum(map(sum, a)):
        return None
    return weights


def B(d):
    return max(1, d*d//4)


def check_paths(a, d, m, score):
    n = len(d)
    J, parts = integer_break(m)
    bonus = sum(comb(w, 2) for w in parts)
    assert score+2 <= 2*J
    assert score <= budget.best(m)
    if score == budget.best(m):
        if n == 2:
            assert m <= 9
        else:
            weights = sorted(a[i][j] for i, j in combinations(range(n), 2) if a[i][j])
            assert m >= 9 and list(sorted(parts)) == weights
            assert connected(a, range(n)) and all(sum(bool(w) for w in row) == 2 for row in a)
    all_labels = (1 << n)-1
    p = path_table(a)
    for x, y in combinations(range(n), 2):
        value = p(x, y, all_labels)
        assert value == p(y, x, all_labels) <= J
        assert score + 6*value <= 6*J + bonus
        if score + 6*value == 6*J + bonus:
            assert is_bundled_path(a, x, y)
        if m >= 2 and 8*value > 7*J:
            weights = is_bundled_path(a, x, y)
            assert weights and value == prod(weights) and 9*value in (9*J, 8*J)
        middle = [d[i] for i in range(n) if i not in (x, y)]
        w2 = d[x]*d[y]*prod(B(k) for k in middle)
        assert value*value <= w2
        if all(v >= 4 for v in middle) and max(d) <= 6 and 18**2*value**2 > 17**2*w2:
            weights = is_bundled_path(a, x, y)
            assert weights and all(abs(a-b) <= 1 for a, b in zip(weights, weights[1:]))
        if m != 1:
            for z in range(n):
                assert 2*(p(z, x, all_labels)+p(z, y, all_labels)) <= 3*J


def check_degrees():
    for n, bound in ((2, 14), (3, 16), (4, 12), (5, 9), (6, 8)):
        pairs = list(combinations(range(n), 2))
        for m in range((n+1)//2, bound+1):
            extrema = {}
            connected_low = {}
            for indices in combinations_with_replacement(range(len(pairs)), m):
                d = [0]*n
                for index in indices:
                    x, y = pairs[index]
                    d[x] += 1
                    d[y] += 1
                if not d[0] or d != sorted(d):
                    continue
                d = tuple(d)
                edges = [pairs[i] for i in indices]
                a = matrix(n, edges)
                value = circuits(a)
                assert value == support_count(a)
                if m <= 7:
                    assert value == edge_sets(n, edges)
                check_paths(a, d, m, value)
                if d not in extrema:
                    extrema[d] = [value, value]
                extrema[d] = min(extrema[d][0], value), max(extrema[d][1], value)
                if connected(a, range(n)):
                    connected_low[d] = min(value, connected_low.get(d, value))
            for d, (low, high) in extrema.items():
                rank = m-n+1
                if rank > 0:
                    assert (low == rank) == cactus(d) == (connected_low[d] == rank)
                assert first_excess(d) == (low if low <= max(0, rank)+1 else None)
                beta = max(d.count(1), sum(x % 2 for x in d)//2)
                if n >= 3 and m+beta == 2*n and rank > 0:
                    assert (low == rank+1) == (
                        beta > d.count(1) and any(x >= 5 and x % 2 for x in d))
                if m-d[-1] <= 3:
                    for (value, a), target in zip(hub_extrema(d), (low, high)):
                        assert tuple(map(sum, a)) == d
                        assert value == support_count(a) == target
                if n >= 3 and d[0] >= 4:
                    a = balanced_cycle(d)
                    if a is not None:
                        assert support_count(a) == circuits(a)


def trees(n):
    if n == 1:
        yield ()
        return
    for code in product(range(n), repeat=n-2):
        vertices = set(range(n))
        edges = []
        for i, node in enumerate(code):
            leaf = min(vertices.difference(code[i:]))
            vertices.remove(leaf)
            edges.append((leaf, node))
        edges.append(tuple(vertices))
        yield edges


def compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for k in range(total+1):
            for xs in compositions(total-k, length-1):
                yield (k,)+xs


def realizable_slots(g, j):
    """Enumerate typed trees on groups and ordinary circuit nodes."""
    signatures = set()
    for edges in trees(g+j):
        if any(min(e) >= g for e in edges):
            continue
        if any(sum(i in e for e in edges) < 2 for i in range(g, g+j)):
            continue
        internal = [(a, b) for a, b in edges if max(a, b) < g]
        base = Counter(min(e) for e in edges if max(e) >= g)
        for choices in product(range(3), repeat=len(internal)):
            bridges, at, required = [0]*g, base.copy(), 0
            for (a, b), choice in zip(internal, choices):
                if not choice:
                    bridges[a] += 1
                    bridges[b] += 1
                else:
                    start, end = (a, b) if choice == 1 else (b, a)
                    at[start] += 1
                    required |= 1 << end
            slots = tuple(at[i] for i in range(g))
            for marks in range(1 << g):
                if (required & marks) == required:
                    signatures.add((marks, tuple(bridges), slots))
    return signatures


def check_assembly():
    for g in range(1, 5):
        for j in range(g):
            signatures = realizable_slots(g, j)
            for b in range(g):
                for bridges in compositions(2*b, g):
                    for slots in compositions(g+j-1-b, g):
                        for mask in range(1 << g):
                            flags = [bool(mask & (1 << i)) for i in range(g)]
                            if any(not flags[i] and not bridges[i] and not slots[i]
                                   for i in range(g)):
                                continue
                            expected = (mask, bridges, slots) in signatures
                            assert assembly(flags, bridges, slots, j) == expected, (
                                flags, bridges, slots, j, expected)


def check_ratios():
    def choices(k):
        if not k:
            yield ()
            return
        for l in range(1, k+1):
            for n in range(max(1, 3-l), 7-l):
                for tail in choices(k-l):
                    yield ((l, n),)+tail

    def loss(a):
        f = sum(Fraction(l*n, B(n)) for l, n in a)
        h = prod(Fraction(B(n+l), B(n)) for l, n in a)
        return f/h

    def skip(a):
        if len(a) == 1:
            l, n = a[0]
            return abs(l-n) <= 1
        return any(l+n == 3 for l, n in a) and all(n != 3 for l, n in a)

    table = [max(loss(a) for a in choices(k) if not skip(a)) for k in range(1, 7)]
    assert table == [Fraction(x, y) for x, y in (
        (3, 4), (8, 9), (8, 9), (8, 9), (13, 18), (7, 12))]
    for d in range(3, 12):
        J, _ = integer_break(d)
        lower = Fraction(8*J-18, 10*comb(d, 2))
        assert lower >= (Fraction(1, 5) if d <= 5 else Fraction(7, 20))
    for a in (1, 2, 4):
        assert Fraction(a**3, 3**a) < min(Fraction(51, 52), 1-Fraction(a, 156))**6
    for x, lower in ((Fraction(5, 3), 5), (Fraction(13, 12), Fraction(20, 7))):
        assert sum(x**i / factorial(i) for i in range(8)) > lower
    for d, f, left, span in ((5, 260, 4, 1), (11, 169, 2, 4)):
        bad = 4*f + 3*d + Fraction(4*left, 3)
        assert d + 3*span*(bad + 1) + f + left < 9000


def check_budget():
    for m in range(1, 48):
        J, weights = integer_break(m)
        Z = sum(comb(w, 2) for w in weights)
        assert J == budget.peak(m) and (m == 1 or Z == budget.bonus(m))
        assert comb(m, 2) <= budget.best(m) and m+budget.best(m) <= budget.best(m+1)
        if m >= 12:
            assert 9*(comb(m, 2)+2) < 8*J
        if m >= 6:
            assert 6*m + comb(m, 2) < 6*J
        for q in budget.partitions(m):
            p = prod(q)
            assert p <= J and (8*p <= 7*J or 9*p in (9*J, 8*J))
            if len(q) >= 3:
                v = p + sum(comb(a, 2) for a in q)
                assert v <= budget.best(m)
                if v == budget.best(m):
                    assert m >= 9 and list(q) == sorted(weights)


def check_pool():
    """Compare the pool with unrestricted choices of edges off the hub."""
    for s, tail in ((1, (2, 3, 6, 9)), (2, (2, 2, 3, 3, 4, 6, 7, 8, 9)),
                    (3, (2, 2, 2, 2, 3, 3, 3, 4, 5, 6, 7, 8, 9))):
        slots = (1,)*(2*s+1) + tail
        d = slots + (sum(slots)-2*s,)
        offered = pool(d)
        assert len(offered) <= 2*s + sum(2*s//k for k in range(1, s+1))
        assert len(offered) < len(slots)
        low, high = hub_extrema(d)
        endpoints = combinations(range(len(slots)), 2)
        attained = set()
        for edges in combinations_with_replacement(endpoints, s):
            f = Counter(v for e in edges for v in e)
            if any(f[v] > slots[v] for v in f):
                continue
            # Isolated labels off the hub contribute only digons.
            names = sorted(f)
            idx = {v: i for i, v in enumerate(names)}
            a = matrix(len(names)+1, ((idx[u], idx[v]) for u, v in edges))
            for v, j in idx.items():
                a[j][-1] = a[-1][j] = slots[v]-f[v]
            attained.add(circuits(a)+sum(comb(x, 2) for v, x in enumerate(slots)
                                         if v not in f))
        assert (min(attained), max(attained)) == (low[0], high[0])


def check_examples():
    for d in ((4, 4, 4), (5, 5, 5, 5), (4, 5, 5, 6, 7, 7, 8)):
        a = balanced_cycle(d)
        assert a is not None
        twice = sum(comb(x//2, 2)+comb((x+1)//2, 2) for x in d)
        assert (circuits(a)-twice//2)**2 == prod(B(x) for x in d)
    assert balanced_cycle((4, 4, 6, 6)) is None
    big = 10**120
    d = (1, 3, big-4, big-2)
    assert sum(d)//2 == big-1
    for score, a in hub_extrema(d):
        assert tuple(map(sum, a)) == d
        assert support_count(a) == score


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    check_examples()
    check_pool()
    check_ratios()
    check_assembly()
    check_budget()
    check_degrees()
    print("Circuit, path, degree, assembly and rational estimates passed.")
