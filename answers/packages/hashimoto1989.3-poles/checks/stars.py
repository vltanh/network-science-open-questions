"""Exact checks for the edge representations, using rational arithmetic."""
from fractions import Fraction as F
from itertools import product
from math import lcm, prod


def determinant(rows):
    mat = [list(map(F, row)) for row in rows]
    det = 1
    for j, row in enumerate(mat):
        if not row[j]:
            for k in range(j + 1, len(mat)):
                if mat[k][j]:
                    mat[k], mat[j] = row, mat[k]
                    row = mat[j]
                    det *= -1
                    break
            else:
                return 0
        det *= row[j]
        for lower in mat[j + 1:]:
            scale = lower[j] / row[j]
            for i in range(j, len(row)):
                lower[i] -= scale * row[i]
    return det


def parameters(s, a):
    b = F(prod(s), prod(a))
    c = [F(prod(x - t for t in s), x * prod(x - y for y in a if y != x))
         for x in a]
    assert min(c) > 0 and sum(c) < b and b > max(s)
    assert b + sum(a) - sum(c) == sum(s)
    return b, c


def spectral(s, a):
    b, c = parameters(s, a)
    w = [y / (x + 1) for x, y in zip(a, c)]
    w = [b + 1 - sum(w)] + w
    alpha = [-1] + a
    assert min(w) > 0 and len(set(alpha)) == len(s)
    for t in [0] + s:
        rows = [[(t - x) * (i == j) + x * w[j] for j, x in enumerate(alpha)]
                for i in range(len(s))]
        assert determinant(rows) == prod(t - y for y in s)
    return alpha, w


def act(edges, f, side):
    totals = {}
    for e in edges:
        v = e[side]
        totals[v] = totals.get(v, 0) + f[e]
    return {e: totals[e[side]] - f[e] for e in edges}


def lines(k, missing):
    edges = set(product(range(k), repeat=2))
    if missing:
        edges.remove((k - 1, k - 1))
    for side in [0, 1]:
        f = {e: (1, -1)[e[side]] if e[side] < 2 else 0 for e in edges}
        assert act(edges, f, side) == {e: (k - 1)*f[e] for e in edges}
        assert act(edges, f, 1 - side) == {e: -f[e] for e in edges}


def graph(s, tuples):
    edges, left, right, data = set(), [], [], []
    for n, a in enumerate(tuples):
        b, c = parameters(s, a)
        assert all(v.denominator == 1 for v in [b] + c)
        p = {(n, sign): sign for sign in [-1, 1]}
        q = []
        for i, x in enumerate(a):
            group = {(n, i, sign, j): sign for sign in [-1, 1]
                     for j in range(int(c[i]))}
            q.append(group)
            edges.update(((n, sign), v) for v, sign in group.items())
            aux = [(n, i, j) for j in range(x)]
            left.extend(aux)
            edges.update(product(aux, group))
        aux = [(n, j) for j in range(int(b + 1 - sum(c)))]
        right.extend(aux)
        edges.update(product(p, aux))
        data.append((p, q, *spectral(s, a)))
    bound = 2 + max(int(parameters(s, a)[0]) for a in tuples)
    for part in (left, right):
        part.extend(range(bound - len(part)))
    edges.update(product(left, right))
    xset, yset = set(left), set(right)
    assert all(x in xset or y in yset or
               (any((x, t) in edges for t in right) and
                any((t, y) in edges for t in left)) for x, y in edges)
    for side in [0, 1]:
        degrees = {}
        for edge in edges:
            v = edge[side]
            degrees[v] = degrees.get(v, 0) + 1
        assert 2 <= min(degrees.values()) < max(degrees.values())
    assert len(set(sum(w) for _, _, _, w in data)) == len(data)
    for p, q, alpha, w in data:
        def lift(v):
            z = [F(y - v[0], t + 1) for y, t in zip(v[1:], alpha[1:])]
            return {(x, y): p.get(x, 0)*v[0] +
                    sum(h * g.get(y, 0) for h, g in zip(z, q)) for x, y in edges}

        for i in range(len(s)):
            e = [int(i == j) for j in range(len(s))]
            f = lift(e)
            assert act(edges, f, 0) == lift([w[i] - h for h in e])
            assert act(edges, f, 1) == lift([alpha[i] * h for h in e])


if __name__ == "__main__":
    for k in range(3, 9):
        lines(k, True)
        lines(k, False)
    graph([4, 6], [[2], [3]])
    graph([4, 8, 12], [[2, 6]])
    for d in range(2, 9):
        s = [F(j * j + 1, 7) for j in range(1, d + 1)]
        for k in [1, 9, 99]:
            a = [(x * k + y)/(k + 1) for x, y in zip([0] + s, s[:-1])]
            b, c = parameters(s, a)
            m = lcm(*(x.denominator for x in s + a + [b] + c))
            spectral(s, a)
            spectral([int(x * m) for x in s], [int(x * m) for x in a])
    print("Exact edge and product spectrum checks passed.")
