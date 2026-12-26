"""Order cutoffs for the Beauchamp switch, using exact scaled reciprocals."""

from functools import cache
from math import lcm

from trees import measure


def verify_order(n):
    limit = n * (n - 1) // 2
    scale = lcm(*range(1, limit + 1))
    inv = [0] + [scale // t for t in range(1, limit + 1)]

    @cache
    def lower(u, t, h):
        # A rooted component of size u, with root score t in the ambient tree.
        # All scores drop by h, which can be negative.
        if not n - 1 <= t <= limit or not n - 1 <= t - h <= limit:
            return None
        if u == 1:
            return inv[t - h] - inv[t]
        best = None
        for j in range(1, u):
            branch = lower(j, t + n - 2*j, h)
            if branch is None:
                continue
            rest = lower(u-j, t, h)
            if rest is None:
                continue
            candidate = branch + rest
            if best is None or candidate < best:
                best = candidate
        return best

    # An adjacent move has recipient side a, stationary donor side b,
    # and moved component k. The donor's excess score is g.
    for k in range(1, n//2):
        for b in range(1, n//2 - k + 1):
            a = n - b - k
            g = a - b - k
            if n >= 20 and g == 0:
                continue
            for x in range(n - 1, limit + 1):
                w = x + g
                z = w + n - 2*k
                terms = (lower(a, x, k), lower(b, w, -k), lower(k, z, g+k))
                if None not in terms:
                    assert sum(terms) > 0, (n, a, b, k, x, terms)
    lower.cache_clear()


def path_and_star(a, leaves, x):
    w, z = a, a + 1
    n = a + leaves + 1
    edges = [(i, i+1) for i in range(a-1)] + [(x, w)] + [(w, i) for i in range(z+1, n)]
    _, d, s, beta = measure(n, edges + [(w, z)])
    _, _, t, after = measure(n, edges + [(x, z)])
    assert d[x][z] == 2 and d[x][w] == 1
    assert min(s) == s[x] and min(t) == t[x] and after < beta
    assert [v for v in range(n) if s[v] == s[x]] == ([x, w] if n == 20 else [x])
    print(f"Order {n}, index change {after - beta}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization so Python checks assertions.")
    for order in range(4, 27):
        verify_order(order)
    path_and_star(10, 9, 4)
    path_and_star(14, 12, 6)
    print("Order bounds and attaining examples passed.")
