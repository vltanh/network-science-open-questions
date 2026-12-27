"""Integer cost matrices for the sharp examples."""

from itertools import combinations


def matrix(size, weight):
    w = [[0] * size for _ in range(size)]
    for u, v in combinations(range(size), 2):
        w[u][v] = w[v][u] = weight(u, v)
    return w


def patches(k, n):
    """All profitable single swaps have old labels 0 and 1."""
    if k < 2 or n < 1:
        raise ValueError("Require k >= 2 and n >= 1")
    p = [v // n for v in range(k*n)]
    q = p.copy()
    membership = {}
    for j in range(n//2):
        membership[2*j + 1] = membership[2*j] = j
        for i in range(2, k):
            membership[n*i + 2*j] = j
        q[2*j+1], q[n+2*j+1] = 1, 0
    w = matrix(k*n, lambda u, v: int(u not in membership or membership[u] != membership.get(v)))
    return w, p, q


def stairs(k, n):
    """Double all weights to clear halves in the ordered-gain-one example."""
    if k < 3 or n < 2:
        raise ValueError("Require k >= 3 and n >= 2")
    m = k-1
    p = [v // n for v in range(k*n)]
    z, a = 0, 1
    b = n*(1 + (n-1) % m) + n-1
    groups = [{a} | {i*n+r for i in range(1, k)
                      for r in range(t + int(i != 1 + t % m))} for t in range(n)]
    premium = 1 + n*(n-1)
    energy = sum(1 + t*t + (m-1)*(t+1)**2 for t in range(n))
    scale = premium + energy + n + 1

    def toll(v):
        if v == a:
            return scale + premium
        if v == b:
            return scale
        return 2*scale if p[v] else 0

    def weight(u, v):
        if u == z:
            return 2*scale - toll(v)
        return 4*scale - 2*sum(u in group and v in group for group in groups)

    return matrix(len(p), weight), p
