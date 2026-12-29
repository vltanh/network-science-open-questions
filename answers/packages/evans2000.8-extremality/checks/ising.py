"""Exact checks on finite Ising models and regular-tree critical kernels."""

from fractions import Fraction as F
from itertools import combinations, product


def configurations(n):
    return tuple(product((-1, 1), repeat=n))


def graphs(n):
    pairs = tuple(combinations(range(n), 2))
    for flags in product((False, True), repeat=len(pairs)):
        edges = tuple(e for bit, e in zip(flags, pairs) if bit)
        if len(reached(n, edges, 0, set())) == n:
            yield edges


def reached(n, edges, x, cut):
    group = {x}
    for _ in range(n):
        for i, j in edges:
            if i not in cut and j not in cut and (i in group or j in group):
                group.update((i, j))
    return group


def test_finite(n, edges, t):
    # Dropping constant factors gives weight product(1 + t s_i s_j).
    a, b = t.numerator, t.denominator
    law = {}
    for s in configurations(n):
        w = 1
        for i, j in edges:
            w *= b+a*s[i]*s[j]
        law[s] = w
    total = sum(law.values())

    def moment(*vertices):
        num = 0
        for s, weight in law.items():
            for i in vertices:
                weight *= s[i]
            num += weight
        return F(num, total)

    V = range(n)
    tau = [[moment(i, j) for j in V] for i in V]
    for x, y in product(V, repeat=2):
        for u, v in edges:
            cov = moment(x, y, u, v) - tau[x][y]*tau[u][v]
            assert 0 <= cov <= tau[x][u]*tau[y][v]+tau[x][v]*tau[y][u]

    for flags in product((False, True), repeat=n):
        W = {i for i in V if flags[i]}
        D = set(V)-W
        groups = {}
        for s, weight in law.items():
            key = tuple(s[i] for i in sorted(W))
            groups.setdefault(key, {})[s] = weight
        for x in D:
            seen = reached(n, edges, x, W)
            for y in D-seen:
                assert tau[x][y] <= sum(tau[x][z]*tau[z][y] for z in W)
            # The one-site influence with an arbitrary set of additional pins.
            for row in groups.values():
                for z in D-{x}:
                    def cond(sign):
                        sub = [(s, w) for s, w in row.items() if s[z] == sign]
                        return F(sum(s[x]*w for s, w in sub), sum(w for _, w in sub))
                    assert 0 <= cond(1)-cond(-1) <= 2*tau[x][z]

        for size in (1, 2):
            for local in combinations(D, size):
                second = F(0)
                for row in groups.values():
                    value = 0
                    for s, weight in row.items():
                        for i in local:
                            weight *= s[i]
                        value += weight
                    second += F(value**2, sum(row.values())*total)
                assert 0 <= second-moment(*local)**2 <= size*sum(
                    tau[x][z]**2 for x in local for z in W)


def test_tree(b):
    # Degree b+1. The critical edge correlation for phase coexistence is 1/b.
    t = F(1, b)
    for n in range(1, 24):
        assert (b+1)*b**(n-1)*t**n == (b+1)*t
        for depth in range(1, n+1):
            assert b**(n-depth)*t**n == t**depth
        # A shell has an exponentially growing row of squares above the
        # reconstruction threshold. At equality the limit stays positive.
        for square in (F(1, b*b), F(1, b), F(b+1, 2*b)):
            row = (b+1)*b**(n-1)*square**n
            assert (row < (b+1)*t) == (square < t)
            assert (row > (b+1)*t) == (square > t)


if __name__ == "__main__":
    for graph in graphs(4):
        for reliability in (F(0), F(1, 3), F(4, 5)):
            test_finite(4, graph, reliability)
    for branching in (2, 3, 7):
        test_tree(branching)
    print("Exact influence, separator, moment, variance and shell checks passed.")
