"""Metric lower bounds for deletion budgets. All costs are doubled."""

from collections import Counter
from itertools import combinations

from examples import matrix


def add_score(w, u, v, coefficient):
    """Add twice the coefficient times the equality indicator, up to a constant."""
    w[u][v] -= coefficient
    w[v][u] -= coefficient


def shift(w):
    value = 1 + 3*max(abs(c) for row in w for c in row)
    return matrix(len(w), lambda u, v: value + w[u][v])


def cycle(k, d):
    """Blocks of size two. A single forward match forces the others."""
    t = min(k, d)
    if t < 3:
        raise ValueError("Require k, d >= 3")
    old = [v//2 for v in range(2*k)]
    new = old.copy()
    w = matrix(len(old), lambda u, v: 0)
    deleted = tuple(range(0, 2*t, 2))
    for u in deleted:
        forward = (u+2) % (2*t) + 1
        new[forward] = old[u]
        for v in range(2*k):
            if v not in (u, u+1, forward):
                add_score(w, u, v, 2)
    add_score(w, 0, 3, -1)
    return shift(w), old, new, deleted


def layers(k, n, d):
    """Link pairs of exceptions and distribute the row deficits periodically."""
    if k < 4 or n < 3 or d < 2:
        raise ValueError("Require k >= 4, n >= 3, d >= 2")
    q = min(d//2, k//4)
    m = k - 2*q
    h = (n-1)//2
    p = min(m//2, q*h)
    old = [v//n for v in range(k*n)]
    deleted = tuple(range(0, 2*q*n, n))
    ordinary = set(range(k*n)).difference(deleted)
    left, right = deleted[::2], deleted[1::2]
    private = [set(range(a+1, a+n)) for a in left]
    clients = [v for group in private for v in sorted(group)] + [b+1 for b in right]
    tokens = [set(range(b+2, b+n)) for b in right[1:] + right[:1]]
    levels = []
    for j in range(1, h+2):
        short = {r % m for r in range((j-1)*p, j*p)}
        group = set(clients[:q*j + p])
        for r in range(m):
            start = n*(2*q+r)
            group.update(range(start, start + j - int(r in short)))
        levels.append(group)

    def profile(labels):
        return sum(t*t for group in levels for t in Counter(labels[v] for v in group).values())

    initial = profile(old)
    minimum = (m+q)*sum(j*j for j in range(1, h+2))
    eta = minimum - initial + 1
    scale = initial + abs(eta) + 1
    w = matrix(k*n, lambda u, v: -2*sum(u in s and v in s for s in levels))
    for u, v in combinations(deleted, 2):
        if old[u]//2 != old[v]//2:
            add_score(w, u, v, scale)
    for i, (a, b) in enumerate(zip(left, right)):
        for v in ordinary - private[i] - tokens[i]:
            add_score(w, a, v, scale)
        for v in private[i]:
            add_score(w, b, v, scale)
        for e, f in ((a, b), (b, a)):
            for v in range(e+1, e+n):
                add_score(w, e, v, -scale)
                add_score(w, f, v, scale)
                add_score(w, e, f, -scale)
    add_score(w, left[0], right[0], -eta)

    # Each layer has one available place per free label.
    new = old.copy()
    free = [old[b] for b in right] + list(range(2*q, k))
    remaining = ordinary.copy()
    for i, (a, b) in enumerate(zip(left, right)):
        new[b] = old[a]
        for v in tokens[i]:
            new[v] = old[a]
        remaining.difference_update(tokens[i])
    for level in levels:
        for v, label in zip(sorted(level & remaining), free, strict=True):
            new[v] = label
        remaining.difference_update(level)
    for j, v in enumerate(sorted(remaining)):
        new[v] = free[j % len(free)]
    if profile(new) != minimum or Counter(old) != Counter(new):
        raise ArithmeticError("Incorrect merged assignment")
    return shift(w), old, new, deleted
