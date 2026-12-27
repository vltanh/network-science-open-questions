"""Exact circuit counts and degree tests. Matrices use labels 0,...,n-1."""

from bisect import bisect_left
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, prod


def valid(d):
    return d and min(d) > 0 and sum(d) % 2 == 0 and 2 * max(d) <= sum(d)


def matrix(n, edges):
    a = [[0] * n for _ in range(n)]
    for i, j in edges:
        assert 0 <= i < j < n
        a[i][j] += 1
        a[j][i] += 1
    return a


def path_table(a):
    @lru_cache(maxsize=None)
    def p(s, t, vertices):
        if s == t:
            return 1
        allowed = vertices ^ (1 << s)
        return sum(w * p(i, t, allowed) for i, w in enumerate(a[s])
                   if w and allowed & (1 << i))

    return p


def circuits(a):
    p = path_table(a)
    result = 0
    for v in range(len(a)):
        below = (1 << v) - 1
        for i in range(v):
            result += comb(a[v][i], 2)
            for j in range(i):
                result += a[v][i] * a[v][j] * p(i, j, below)
    return result


def pool(degrees):
    """Offer indices for labels away from the final, maximum-degree hub."""
    s = sum(degrees) // 2 - degrees[-1]
    if not s:
        return []
    end = len(degrees) - 1
    chosen = set(range(max(end - 2*s, 0), end))
    for k in range(1, s + 1):
        first = bisect_left(degrees, k, hi=end)
        chosen.update(range(first, min(end, first + 2*s//k)))
    return sorted(chosen)


def hub_extrema(degrees):
    """Return (value, multiplicity matrix) for the minimum and maximum."""
    d = sorted(degrees)
    if not valid(d):
        raise ValueError("expected realizable positive degrees")
    n = len(d)
    s = sum(d) // 2 - d[-1]
    baseline = sum(comb(x, 2) for x in d[:-1])
    best = [None, None]
    for edges in combinations_with_replacement(combinations(pool(d), 2), s):
        f = Counter(i for edge in edges for i in edge)
        if any(f[i] > d[i] for i in f):
            continue
        labels = sorted(f)
        k = len(labels)
        lookup = {i: j for j, i in enumerate(labels)}
        off = matrix(k, ((lookup[i], lookup[j]) for i, j in edges))
        p = path_table(off)
        x = [d[i] - f[i] for i in labels]
        score = baseline + circuits(off)
        score += sum(comb(f[i] + 1, 2) - f[i]*d[i] for i in labels)
        score += sum(p(i, j, (1 << k) - 1) * x[i]*x[j]
                     for i, j in combinations(range(k), 2))
        for a, sign in enumerate([1, -1]):
            if best[a] is None or sign * score < sign * best[a][0]:
                best[a] = score, edges

    def complete(choice):
        value, edges = choice
        a = matrix(n, edges)
        for i in range(n - 1):
            a[-1][i] = a[i][-1] = d[i] - sum(a[i])
        return value, a

    return tuple(map(complete, best))


def assembly(marked, b, u, j):
    """Scalar test on contracted group sums b,u and residual cycle count j."""
    assert len(marked) == len(b) == len(u)
    assert sum(b) % 2 == 0 and j >= 0
    assert all(flag or x + y > 0 for flag, x, y in zip(marked, b, u))
    bridges = sum(b) // 2
    slots = sum(u)
    g = len(b)
    assert slots + bridges == g + j - 1
    positive = sum(x > 0 for x in b)
    if slots == 0:
        return j == 0 and (g == 1 or positive == g)
    inactive = sum(not flag and y == 0 for flag, y in zip(marked, u))
    zero = u.count(0)
    dead = sum(x == y == 0 for x, y in zip(b, u))
    return ((not bridges or positive > bridges) and inactive <= bridges
            and max(dead, zero - bridges) <= slots - 2*j)


def cactus(d):
    beta = max(d.count(1), sum(x % 2 for x in d) // 2)
    return sum(d) // 2 + beta <= 2*(len(d) - 1)


def first_excess(degrees):
    """Minimum if at most one above the forest or rank bound, else None."""
    d = sorted(degrees)
    if not valid(d):
        raise ValueError("expected realizable positive degrees")
    n = len(d)
    m = sum(d) // 2
    r = m - n + 1
    if r <= 0:
        return 0
    if cactus(d):
        return r
    if r < 2 or m > 2*n - 1:
        return None
    for i, j in combinations(range(n), 2):
        if d[i] < 3 or d[j] < 3:
            continue
        # A theta is the only heavy block. Its poles form the marked group.
        residual = (d[i] - 3, d[j] - 3)
        b_min = sum(x % 2 for x in residual)
        cap = sum(residual)
        choices = [range(b_min, cap+1, 2)]
        h = [cap]
        for a in range(n):
            if a not in (i, j):
                h.append(d[a])
                choices.append(range(d[a] % 2, d[a]+1, 2))
        # States record the total bridge degree, Q, I, Z and Z_0.
        states = {(0, 0, 0, 0, 0)}
        for a, (x, options) in enumerate(zip(h, choices)):
            states = {(total+b, q+(b > 0), inactive+(a != 0 and b == x),
                       zero+(b == x), dead+(x == 0))
                      for total, q, inactive, zero, dead in states for b in options}
        g = n - 1
        for total, q, inactive, zero, dead in states:
            assert total % 2 == 0
            bridges = total // 2
            slots = sum(h) // 2 - bridges
            if slots == 0:
                ok = r == 2 and (g == 1 or q == g)
            else:
                ok = ((not bridges or q > bridges) and inactive <= bridges
                      and max(dead, zero-bridges) <= slots - 2*(r-2))
            if ok:
                return r+1
    return None


def balanced_cycle(degrees):
    """Euler tour on half-weights, or None if no balanced cycle exists."""
    d = sorted(degrees)
    if len(d) < 3 or min(d) < 4:
        raise ValueError("expected at least three labels of degree at least four")
    slots = {}
    for i, x in enumerate(d):
        a, b = x//2, (x+1)//2
        slots.setdefault(a, []).append((i, b))
        slots.setdefault(b, []).append((i, a))
    if any(len(ls) % 2 for ls in slots.values()):
        return None
    seen, trail = set(), []
    stack = [(next(iter(slots)), None)]
    while stack:
        v, i = stack[-1]
        if not slots[v]:
            stack.pop()
            if i is not None:
                trail.append((v, i))
            continue
        j, w = slots[v].pop()
        if j not in seen:
            stack.append((w, j))
            seen.add(j)
    if len(trail) != len(d):
        return None
    a = matrix(len(d), [])
    for j, (w, i) in enumerate(trail):
        k = trail[j - 1][1]
        a[i][k] = a[k][i] = w
    assert list(map(sum, a)) == d
    return a


def integer_break(m):
    """Value and digon-maximizing weights for a size-optimal product."""
    if m < 0:
        raise ValueError("negative size")
    if m < 2:
        return 1, [1]*m
    last = (0, 4, 2)[m % 3]
    weights = [3] * ((m-last)//3) + ([last] if last else [])
    return prod(weights), weights


if __name__ == "__main__":
    from sys import argv

    degrees = list(map(int, argv[1:]))
    for name, (score, witness) in zip(("minimum", "maximum"), hub_extrema(degrees)):
        print(name, score)
        for row in witness:
            print(*row)
