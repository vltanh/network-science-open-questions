"""Exact cross-checks by depth-first search. Run with Python 3.10 or later."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod
from random import Random


@cache
def signed(n):
    def epsilon(p):
        return (-1) ** sum(x > y for k, x in enumerate(p) for y in p[k + 1:])
    return tuple((p, epsilon(p)) for p in permutations(range(n)))


def det(a):
    return sum(s * prod(row[p[i]] for i, row in enumerate(a))
               for p, s in signed(len(a)))


def simple(a, v, path=(), weight=1):
    path = path + (v,)
    yield v, frozenset(path), weight
    for j, w in enumerate(a[v]):
        if w and j not in path:
            yield from simple(a, j, path, weight * w)


def matrix(a):
    out = [[0] * len(a) for _ in a]
    for i, row in enumerate(out):
        for j, _, weight in simple(a, i):
            row[j] += weight
    return out


def terminals(a, marks):
    """Enumerate the actual terminal lists, including returns before the end."""
    sums = [[int(i == j) for j in range(len(a))] for i in range(len(a))]
    for i, row in enumerate(a):
        for k, w in enumerate(row):
            if w:
                for j, tail, value in simple(a, k):
                    if (i in tail) == ((i, k) in marks):
                        sums[i][j] += (-1 if i in tail else 1) * w * value
    return sums


def select(a, u, t):
    return [[a[i][j] for j in t] for i in u]


def diagrams(a, marks, tips, u, t):
    pair = dict(zip(u, t))

    def weight(i, x):
        if x in pair:
            return tips[i][pair[x]]
        return 1 if x == i else -a[i][x] if (i, x) in marks else 0

    return sum(s * prod(weight(i, x) for x, i in enumerate(p))
               for p, s in signed(len(a)))


def disjoint(a, u, t):
    """Enumerate vertex-disjoint linkings independently of auxiliary slots."""
    def visit(ends, used):
        if not ends:
            return 1
        return sum(w * visit(ends[1:], used | path)
                   for v, path, w in simple(a, u[len(u) - len(ends)])
                   if v == ends[0] and used.isdisjoint(path))

    return sum(s * visit(tuple(t[i] for i in p), frozenset())
               for p, s in signed(len(t)))


def cases(n, ordered=True):
    for k in range(n + 1):
        for u in combinations(range(n), k):
            yield from ((u, t) for t in
                        (permutations if ordered else combinations)(range(n), k))


def check(a, marks, ordered=True):
    p = matrix(a)
    tips = terminals(a, marks)
    dag = all((i, j) in marks or not w
              for i, row in enumerate(a) for j, w in enumerate(row))
    for u, t in cases(len(a), ordered):
        value = det(select(p, u, t))
        assert diagrams(a, marks, tips, u, t) == value, (a, marks, u, t)
        if dag:
            assert disjoint(a, u, t) == value, (a, u, t)


def small():
    for n in range(4):
        arcs = tuple(permutations(range(n), 2))
        for bits in product((0, 1), repeat=len(arcs)):
            a = [[0] * n for _ in range(n)]
            for (i, j), w in zip(arcs, bits):
                a[i][j] = w
            forward = [(i, j) for i, j in arcs if i < j and a[i][j]]
            for k in range(len(forward) + 1):
                for marks in combinations(forward, k):
                    check(a, set(marks))
    rng = Random(1982)
    for n in (4, 5):
        for _ in range(6):
            a = [[rng.choice((0, 0, -1, 2, 3)) for _ in range(n)] for _ in range(n)]
            order = rng.sample(range(n), n)
            marks = set(combinations(order, 2))
            check(a, marks, False)
            check([[w if (i, j) in marks else 0 for j, w in enumerate(row)]
                   for i, row in enumerate(a)], marks, False)


def circuits():
    for w in ((), (5,), (-1, -1), (2, 0, -1), (2, 3, 1, -1),
              (1, -1, 1, -1, 1), (2, Fraction(1, 2), 1, 1)):
        n = len(w)
        a = [[weight if (i + 1) % n == j else 0 for j in range(n)]
             for i, weight in enumerate(w)]
        p = matrix(a)
        assert det(p) == (1 - prod(w)) ** max(n - 1, 0)
        for u, t in cases(n, n < 5):
            for z in t:
                line = [row if i != z else [0] * n for i, row in enumerate(a)]
                v = disjoint(line, u, t)
                assert det(select(p, u, t)) == (1 - prod(w)) ** (len(u) - 1) * v


def transfer(c, m, n):
    size = m + n + 2
    a = [[0] * size for _ in range(size)]
    for i, row in enumerate(c):
        a[i][-2:] = [1, 1]
        for j, weight in enumerate(row):
            a[m + j][i] = weight
    for gate in a[-2:]:
        gate[m:m+n] = [1] * n
    result = []
    for i in range(m):
        row = [0] * n
        for v, path, weight in simple(a, i):
            if m <= v < m + n:
                assert path.intersection({size - 2, size - 1})
                assert len(path) in (3, 6)
                row[v - m] += weight
        result.append(row)
    return result


def gates():
    for k in range(11):
        c = [[int(i == j) for i in range(k)] for j in range(k)]
        r = transfer(c, k, k)
        assert r == [[2 * (k - 1 + x) for x in row] for row in c]
        if k < 8:
            assert det(r) == 2 ** k * (1 + k * (k - 1))
    for m, n in ((0, 3), (3, 0), (1, 1), (3, 4), (5, 3), (4, 4)):
        h = [[(2 * i + 3 * j) % 7 - 3 for j in range(n)] for i in range(m)]
        for scale in (1, Fraction(1, 2)):
            c = [[scale * x - 1 for x in row] for row in h]
            for row in c:
                row.append(-sum(row))
            c.append([-sum(row[j] for row in c) for j in range(n + 1)])
            got = transfer(c, m + 1, n + 1)
            assert [row[:n] for row in got[:m]] == [
                [2 * scale * x for x in row] for row in h]
            if scale == 1:
                reduced = transfer([[x % 6 for x in row] for row in c], m + 1, n + 1)
                assert [[x % 6 for x in row] for row in got] == [
                    [x % 6 for x in row] for row in reduced]

    # Left vertices 0,1,2. Gates 3,4. Right vertices 5,6,7.
    adj = ((3, 4), (3,), (4,), (5, 6), (6, 7), (0,), (0,), ())
    a = [[int(j in row) for j in range(8)] for row in adj]
    u, t = range(3), range(5, 8)
    r = select(matrix(a), u, t)
    assert r == [[1, 2, 1], [1, 2, 2], [1, 1, 1]] and det(r) == 1
    assert all(path.intersection({3, 4})
               for i in u for v, path, _ in simple(a, i) if v in t)
    assert disjoint(a, u, t) == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so assertions are active")
    small()
    circuits()
    gates()
    print("OK. Signed diagrams, disjoint linkings, circuit cuts and separator examples.")
