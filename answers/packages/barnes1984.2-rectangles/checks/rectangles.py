"""Direct finite tests of the grouped residual rule, using exact arithmetic."""

from collections import defaultdict
from fractions import Fraction
from itertools import product


def tables(m, n, values):
    for flat in product(values, repeat=m * n):
        yield [list(flat[n*i:n*(i+1)]) for i in range(m)]


def groupings(m):
    for cuts in product((False, True), repeat=m - 1):
        g = [0]
        for i, cut in enumerate(cuts, 1):
            g.append(i if cut else g[-1])
        yield g


def margins(x):
    return tuple(map(sum, x)), tuple(map(sum, zip(*x)))


def prefixes(x):
    return [[sum(sum(row[:j]) for row in x[:i]) for j in range(len(x[0]) + 1)]
            for i in range(len(x) + 1)]


def regular(g, cap):
    for i, line in enumerate(cap):
        for j, v in enumerate(line):
            if v < 0:
                return False
            for r in range(g[i], i + 1):
                for s in range(j + 1):
                    if cap[r][s] > v or cap[r][j] + line[s] > v + cap[r][s]:
                        return False
    return True


def fits(x, g, cap):
    return all(sum(sum(row[:j+1]) for row in x[g[i]:i+1]) <= v
               for i, line in enumerate(cap) for j, v in enumerate(line))


def greedy(a, b, g, cap):
    x = [[0] * len(b) for _ in a]
    for i, supply in enumerate(a):
        for j, demand in enumerate(b):
            used = sum(sum(row[:j+1]) for row in x[g[i]:i+1])
            x[i][j] = min(supply - sum(x[i][:j]),
                          demand - sum(row[j] for row in x[:i]),
                          cap[i][j] - used)
    return x


def by_prefix(a, b, g, cap):
    f = [[0] * (len(b) + 1) for _ in range(len(a) + 1)]
    for j, demand in enumerate(b, 1):
        for i, supply in enumerate(a, 1):
            f[i][j] = min(f[i-1][j] + supply, f[i][j-1] + demand,
                          f[g[i-1]][j] + cap[i-1][j-1])
    return f


def nonnegative(x):
    return all(min(line) >= 0 for line in x)


def check(a, b, g, cap, candidates):
    x = greedy(a, b, g, cap)
    f = prefixes(x)
    assert f == by_prefix(a, b, g, cap) and fits(x, g, cap)
    m, n = len(a), len(b)
    for i, j in product(range(1, m + 1), range(1, n + 1)):
        assert f[i][j] - f[i-1][j] <= a[i-1]
        assert f[i][j] - f[i][j-1] <= b[j-1]
    if not regular(g, cap):
        return
    assert nonnegative(x)
    for i, j in product(range(1, m + 1), range(1, n + 1)):
        k = g[i-1]
        for r, s in product(range(k, i), range(j)):
            assert f[r][j] + f[i][s] - f[r][s] <= f[k][j] + cap[i-1][j-1]
    feasible = [y for y in candidates if fits(y, g, cap)]
    assert bool(feasible) == (margins(x) == (a, b)) == (f[m][n] == sum(a))
    for y in feasible:
        t = prefixes(y)
        assert all(f[i][j] >= t[i][j] for i, j in product(range(m+1), range(n+1)))
        # The mixed reward differences for c(i,j) = i^2 j are 2i+1.
        gap = sum(i*i*j*(x[i][j] - y[i][j]) for i, j in product(range(m), range(n)))
        assert gap == sum((2*i+1)*(f[i+1][j+1] - t[i+1][j+1])
                          for i, j in product(range(m), range(n)))
        assert gap >= 0


def exhaustive(m, n, values):
    by_margin = defaultdict(list)
    for x in tables(m, n, range(3)):
        if sum(map(sum, x)) <= 2:
            by_margin[margins(x)].append(x)
    k = max(values)
    for g in groupings(m):
        for cap in tables(m, n, values):
            large = greedy([n*(k+1)]*m, [m*(k+1)]*n, g, cap)
            assert nonnegative(large) == regular(g, cap)
            for (a, b), candidates in by_margin.items():
                check(a, b, g, cap, candidates)


def examples():
    unit = (1, 1, 1)
    one_group = [0, 0, 0]
    cap = [[0, 1, 1], [1, 1, 2], [1, 2, 3]]
    y = [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
    assert not regular(one_group, cap)
    assert margins(y) == (unit, unit) and fits(y, one_group, cap)
    assert greedy(unit, unit, one_group, cap) == [[0, 1, 0], [1, -1, 1], [0, 1, 0]]
    half = Fraction(1, 2)
    cap = [[half, 1, 1], [half, 1, 2], [1, 1, 1]]
    assert regular([0, 0, 2], cap)
    check(unit, unit, [0, 0, 2], cap, [y])
    check((1,), (1,), [0], [[0]], [[[1]]])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run the checks.")
    exhaustive(2, 2, range(-1, 3))
    exhaustive(3, 2, range(2))
    examples()
    print("Grouped prefixes, dominance, feasibility, rewards and cap tests passed.")
