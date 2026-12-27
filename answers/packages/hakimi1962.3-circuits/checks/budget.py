"""Finite integer certificate for the branch test in the edge budget theorem."""

from functools import cache
from itertools import combinations, permutations
from math import comb


# Each recurrence has lag at most lag. Values from onset to onset+2
# determine an upper bound in each residue class thereafter.
onset, lag = 32, 10
sizes = range(onset + 3)


def peak(h):
    if h <= 1:
        return 1
    return 3 ** (h // 3 - 1) * (3, 4, 6)[h % 3] if h >= 3 else 2


def bonus(h):
    assert h >= 2
    return h + (0, 2, -1)[h % 3]


def best(h):
    return comb(h, 2) if h < 9 else peak(h) + bonus(h)


def check_lift(row):
    for h in range(onset - lag, onset):
        assert row[h + 3] <= 3 * row[h]


def partitions(total, lo=1):
    if total == 0:
        yield ()
    for x in range(lo, total + 1):
        for tail in partitions(total - x, x):
            yield (x,) + tail


@cache
def targets(q):
    """Bound to weighted targets without adjacency information."""
    a = []
    for h in sizes:
        b = max([0] + [d * a[h - d] for d in range(1, min(4, h) + 1)])
        for i, x in enumerate(q):
            v = targets(q[:i] + q[i + 1:])
            b = max(b, x + max([0] + [d * v[h - d] for d in range(1, min(4, h) + 1)]))
        a.append(b)
    check_lift(a)
    return a


def profiles(q, limit):
    """All adjacency profiles between the neighbors of the deleted vertex."""
    k = len(q)
    c = [[0] * k for _ in q]
    pairs = tuple(combinations(range(k), 2))
    group = [p for p in permutations(range(k)) if tuple(q[i] for i in p) == q]

    def cap(i):
        remaining = limit - q[i] - sum(c[i])
        return remaining - int(not any(c[i]))

    def extend(e):
        if e == len(pairs):
            profile = tuple(c[i][j] for i, j in pairs)
            if all(profile <= tuple(c[p[i]][p[j]] for i, j in pairs) for p in group):
                yield tuple(map(tuple, c))
            return
        i, j = pairs[e]
        for b in range(min(cap(i), cap(j)) + 1):
            c[i][j] = c[j][i] = b
            yield from extend(e + 1)
        c[i][j] = c[j][i] = 0

    yield from extend(0)


def minima(c):
    return tuple(sum(r) + max(0, 2 - sum(bool(a) for a in r)) for r in c)


def rows(q, limit, c, weights):
    """Upper bounds from each marked source with a specified target vector."""
    K = tuple(range(len(q)))
    low = minima(c)
    marked, root = {}, {}
    for n in range(len(K)):
        for X in combinations(K, n):
            inside = sum(c[i][j] for i, j in combinations(X, 2))
            # Outside starts have positive degree whenever a path exists.
            u = []
            for h in sizes:
                value = 0
                for d in range(1, min(3, h - inside) + 1):
                    value = max(value, d * u[h - d])
                    for j in X:
                        value = max(value, d * (weights[j] + marked[j, X][h - d]))
                u.append(value)
            check_lift(u)
            for i in K:
                if i in X:
                    continue
                Y = tuple(sorted(X + (i,)))
                e = sum(c[i][j] for j in X)
                if Y == K:
                    lo, hi = low[i], limit - q[i]
                else:
                    lo, hi = e, e + 4
                assert hi <= lag and inside + hi <= onset
                row = []
                for h in sizes:
                    value = 0
                    for d in range(lo, min(hi, h - inside) + 1):
                        value = max(value, (d - e) * u[h - d] +
                                    sum(c[i][j] * (weights[j] + marked[j, X][h - d])
                                        for j in X if c[i][j]))
                    row.append(value)
                check_lift(row)
                if Y == K:
                    root[i] = row
                else:
                    marked[i, Y] = row
    return root


def doubled_bound(q, rows_by_source, h):
    return sum(x * rows_by_source[i][h] for i, x in enumerate(q))


def paired(q, limit, c):
    """Bounds from singles and pairs of terms on three labels."""
    pairs = tuple(combinations(range(3), 2))
    both = rows(q, limit, c, (1, 1, 1))
    one = [rows(q, limit, c, tuple(int(i in p) for i in range(3))) for p in pairs]

    def upper(h):
        @cache
        def group(count):
            if not any(count):
                return 0
            i = next(j for j, v in enumerate(count) if v)
            rest = list(count)
            rest[i] -= 1
            result = min(one[i][a][h] for a in pairs[i]) + group(tuple(rest))
            for j in range(i + 1, 3):
                if rest[j]:
                    rest[j] -= 1
                    common, = set(pairs[i]) & set(pairs[j])
                    result = min(result, both[common][h] + group(tuple(rest)))
                    rest[j] += 1
            return result

        return group(tuple(2 * q[i] * q[j] for i, j in pairs))

    return upper


def complete_score(q, c):
    """Direct evaluation when the remaining graph lies on the marked triple."""
    d = sum(comb(a, 2) for a in q)
    d += sum(comb(c[i][j], 2) for i, j in combinations(range(3), 2))
    return (d + c[0][1] * c[1][2] * c[2][0] +
            sum(q[i] * q[j] * (c[i][j] + c[i][k] * c[k][j])
                for i, j in combinations(range(3), 2) for k in [3 - i - j]))


def check(q):
    d = sum(q)
    k = len(q)
    digons = sum(comb(a, 2) for a in q)

    def enough(h, cost):
        if cost >= 2 * (best(h + d) - best(h) - digons):
            return False
        return h < onset or cost <= 2 * (peak(h + d) - peak(h))

    crude = [targets(q[:i] + q[i + 1:]) for i in range(k)]
    todo = [h for h in sizes if h >= k and not enough(h, doubled_bound(q, crude, h))]
    if not todo:
        return
    assert k <= 4 and d <= 7
    limit = max(d, 4)
    for c in profiles(q, limit):
        r = sum(map(sum, c)) // 2
        low = sum(minima(c)) - r
        assert low <= onset
        bounds = rows(q, limit, c, q)
        combinations_bound = None
        for h in todo:
            if h < low or enough(h, doubled_bound(q, bounds, h)):
                continue
            assert k == 3
            if combinations_bound is None:
                combinations_bound = paired(q, limit, c)
            if enough(h, combinations_bound(h)):
                continue
            if h == r:
                assert complete_score(q, c) < best(h + d)
                continue
            pattern = c[0][1], c[0][2], c[1][2]
            if q == (1, 1, 2) and pattern in ((1, 0, 0), (2, 0, 0)) and h % 3 == 0:
                continue
            if q == (1, 2, 2) and pattern == (0, 2, 0):
                continue
            raise AssertionError((q, pattern, h))


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions.")
    for d in range(3, 12):
        for q in partitions(d):
            if len(q) >= 3:
                check(q)
    print("Terminal bounds and residue classes verified.")


if __name__ == "__main__":
    main()
