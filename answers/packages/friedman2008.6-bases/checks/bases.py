"""Exact small cases for exterior bases in permutation traces."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import factorial, isqrt, prod


def falling(n, a):
    return prod(n - j for j in range(a))


def profiles(k, cyclic, p=2):
    """Canonical exploration of closed words, assigning new vertex names in order."""
    counts = Counter()
    labels = tuple(range(2 * p))

    def visit(word, v, x, darts, edges):
        if len(word) == k:
            if x == 0 and (not cyclic or word[0] != word[-1] ^ 1):
                counts[(v, edges)] += 1
            return
        for a in labels:
            if word and word[-1] == a ^ 1:
                continue
            if (x, a) in darts:
                visit(word + (a,), v, darts[x, a], darts, edges)
                continue
            for y in range(v + 1 if len(word) + 1 < k else 1):
                if (y, a ^ 1) in darts:
                    continue
                e = list(edges)
                e[a // 2] += 1
                d = dict(darts)
                d[x, a] = y
                d[y, a ^ 1] = x
                visit(word + (a,), max(v, y + 1), y, d, tuple(e))

    visit((), 1, 0, {}, (0,) * p)
    return counts


def direct(k, n):
    """Average ordinary and cyclic traces over all pairs of permutations."""
    perms = tuple(permutations(range(n)))
    total = [0, 0]
    for a, b in product(perms, repeat=2):
        maps = (a, tuple(map(a.index, range(n))), b, tuple(map(b.index, range(n))))
        for root in range(n):
            for first in range(4):
                layer = Counter({(maps[first][root], first): 1})
                for _ in range(1, k):
                    nxt = Counter()
                    for (x, prev), mult in layer.items():
                        for j, f in enumerate(maps):
                            if j != prev ^ 1:
                                nxt[f[x], j] += mult
                    layer = nxt
                for (x, last), mult in layer.items():
                    if x == root:
                        total[0] += mult
                        if first != last ^ 1:
                            total[1] += mult
    return tuple(Fraction(a, factorial(n) ** 2) for a in total)


def evaluate(counts, n):
    return sum(Fraction(mult * falling(n, v), prod(falling(n, e) for e in sizes))
               for (v, sizes), mult in counts.items() if v <= n)


def coefficient(counts, i):
    total = 0
    for (v, sizes), mult in counts.items():
        j = i - sum(sizes) + v
        if j < 0:
            continue
        c = [mult] + [0] * j
        for a in range(v):
            for l in reversed(range(1, j + 1)):
                c[l] -= a * c[l - 1]
        for e in sizes:
            for a in range(e):
                for l in range(1, j + 1):
                    c[l] += a * c[l - 1]
        total += c[j]
    return total


def traces():
    cyclic = {}
    for k in range(1, 7):
        pairs = [profiles(k, c) for c in (False, True)]
        for n in range(1, 5):
            assert tuple(evaluate(P, n) for P in pairs) == direct(k, n)
        for i in range(4):
            cyclic[k, i] = coefficient(pairs[1], i)
            ordinary = coefficient(pairs[0], i)
            tail = sum(2 * 3 ** (l - 1) * cyclic[k - 2*l, i] for l in range(1, (k+1)//2))
            assert ordinary == cyclic[k, i] + tail
        print("degree 4, length", k, "coefficients", [coefficient(pairs[0], i) for i in range(4)])
    for k in range(1, 11):
        P = profiles(k, False, 1)
        assert coefficient(P, 0) == 2 * sum(k % a == 0 for a in range(1, k + 1))
        assert all(coefficient(P, i) == 0 for i in range(1, 4))


def determinant(rows):
    """Fraction-free elimination with row pivoting."""
    a = [list(row) for row in rows]
    prev = sign = 1
    for k in range(len(a) - 1):
        if not a[k][k]:
            h = next((i for i in range(k + 1, len(a)) if a[i][k]), None)
            if h is None:
                return 0
            a[k], a[h] = a[h], a[k]
            sign *= -1
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                v = a[i][j] * a[k][k] - a[i][k] * a[k][j]
                assert v % prev == 0
                a[i][j] = v // prev
        prev = a[k][k]
    return sign * a[-1][-1]


def turn_det(edges, lengths, t):
    """det(diag(t^length) − H) on oriented edges."""
    darts = [d for u, v in edges for d in ((u, v), (v, u))]
    return determinant([[(t ** lengths[i // 2] if i == j else 0)
                         - int(v == x and j != i ^ 1) for j, (x, _) in enumerate(darts)]
                        for i, (_, v) in enumerate(darts)])


def expand(edges, lengths):
    result = []
    label = 1 + max(max(edge) for edge in edges)
    for (u, v), a in zip(edges, lengths, strict=True):
        for _ in range(a - 1):
            result.append((u, label))
            u = label
            label += 1
        result.append((u, v))
    return result


def label_mass(edges):
    """Count folded labelings and divide by the order of the dart automorphism group."""
    count = 0
    for labels in product(range(4), repeat=len(edges)):
        seen = set()
        for (u, v), a in zip(edges, labels, strict=True):
            seen.update(((u, a), (v, a ^ 1)))
        count += len(seen) == 2 * len(edges)
    verts = range(1 + max(max(edge) for edge in edges))
    pairs = Counter(tuple(sorted(e)) for e in edges)
    aut = sum(Counter(tuple(sorted((p[u], p[v]))) for u, v in edges) == pairs
              for p in permutations(verts))
    aut *= prod(factorial(m) for m in pairs.values()) * 2 ** sum(u == v for u, v in edges)
    return Fraction(count, aut)


def small_cores():
    rose = [(0, 0)] * 2
    theta = [(0, 1)] * 3
    bell = [(0, 0), (1, 1), (0, 1)]
    for edges, lengths, mass in [
        (rose, (1, 1), 1), (rose, (1, 2), 2), (rose, (1, 3), 6),
        (theta, (1, 1, 1), 2), (bell, (1, 1, 1), 2),
    ]:
        full = expand(edges, lengths)
        assert label_mass(full) == mass
        for t in range(-6, 7):
            val = turn_det(edges, lengths, t)
            assert turn_det(full, [1] * len(full), t) == val
            if edges == rose:
                b = lengths[1]
                assert val == (t-1) * (t**b-1) * (t**(b+1)-t**b-t-3)
            elif edges == theta:
                assert val == (t*t-4) * (t*t-1)**2
            else:
                assert val == (t-1)**2 * ((t**2-t)**2 - 4)
    for edges in (rose, theta, bell):
        for lent in product(range(1, 4), repeat=len(edges)):
            full = expand(edges, lent)
            for t in (-3, -1, 0, 2, 4):
                assert turn_det(edges, lent, t) == turn_det(full, [1] * len(full), t)
    # Critical bouquet at q=9, followed by a path and a terminal loop.
    tail = [(0, 0), (0, 0), (0, 1), (1, 1)]
    for m in range(1, 10):
        for t in range(-5, 6):
            poly = (t-3) * (t-1) * t ** (2*m) - 8
            assert turn_det(tail, [1, 1, m, 1], t) == (t-1)**3 * (t+1) * poly
        assert (4-3)*(4-1)*4**(2*m) > 8


def thresholds():
    for p in range(2, 10001):
        q = 2*p - 1
        rank = (isqrt(q) + 1) // 2 + 1
        assert (2*rank - 3)**2 <= q < (2*rank - 1)**2
        assert (rank < p) == (p > 2)
        assert ((2*rank - 3)**2 == q) == (isqrt(q)**2 == q)


if __name__ == "__main__":
    thresholds()
    small_cores()
    traces()
    print("Exterior base checks passed.")
