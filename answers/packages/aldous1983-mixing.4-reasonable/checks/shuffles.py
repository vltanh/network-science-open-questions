"""Exact checks on small decks and on shuffles with many small atoms."""

from collections import deque
from itertools import combinations, permutations, product


def mul(a, b):
    return tuple(a[j] for j in b)


def inv(a):
    return tuple(a.index(i) for i in range(len(a)))


def parity(a):
    return sum(x > y for x, y in combinations(a, 2)) % 2


def swap(n, i, j):
    a = list(range(n))
    a[i], a[j] = a[j], a[i]
    return tuple(a)


def distances(group, moves, signed=False, limit=None):
    """Breadth-first search, optionally keeping the exponent sum."""
    letters = [(g, 1) for g in moves] + [(inv(g), -1) for g in moves]
    start = (group[0], 0)
    queue = deque([start])
    seen = {start: 0}
    zero = {group[0]: 0}
    while queue and len(zero) < len(group):
        x, z = queue.popleft()
        d = seen[x, z] + 1
        if limit is not None and d > limit:
            break
        for g, sign in letters:
            y = mul(x, g)
            w = z + sign if signed else 0
            if (y, w) not in seen:
                seen[y, w] = d
                queue.append((y, w))
                if w == 0:
                    zero[y] = d
    return zero


def subsets(s):
    for i in range(len(s) + 1):
        for t in combinations(s, i):
            yield frozenset(t)


def small(n):
    group = tuple(permutations(range(n)))
    m = len(group)
    balanced = {}
    subgroups = set()
    for moves in subsets(group):
        dist = distances(group, moves)
        both = len(set(map(parity, moves))) == 2
        if len(dist) < m:
            subgroups.add(frozenset(dist))
        bound = 4 * max(dist.values()) + 2
        horizon = distances(group, moves, signed=True, limit=bound)
        good = len(dist) == m and both
        assert (len(horizon) == m) == good
        balanced[moves] = max(horizon.values()) if good else None

    # Independent enumeration of complements and proper subgroups.
    # Normalize integer weights only in the inequalities that need them.
    shift = [[group.index(mul(x, inv(g))) for x in group] for g in group]
    odds = frozenset(g for g in group if parity(g))
    for weights in product(range(3), repeat=m):
        mass = sum(weights)
        if mass == 0:
            continue
        count = dict(zip(group, weights))
        excluded = {s: mass - sum(count[g] for g in s) for s in balanced}
        d = min(excluded[s] for s in subgroups | {odds})
        assert d == min(excluded[s] for s in balanced if balanced[s] is None)
        assert all(balanced[s] is not None for s in balanced if excluded[s] < d)

        def step(v):
            return [sum(w * v[row[j]] for row, w in zip(shift, weights)) for j in range(m)]

        # Unnormalized convolution starting from the identity.
        dist = [1] + [0] * (m - 1)
        for t in range(1, 10):
            dist = step(dist)
            total = mass**t
            assert sum(dist) == total
            if 2 * sum(abs(m * x - total) for x in dist) <= m * total:
                assert 4 * t * d >= mass
                for s in balanced:
                    if 4 * t * excluded[s] < mass:
                        assert balanced[s] <= 2 * t
                break

        # Place every nonzero time slice over a common denominator.
        # The cyclic seam is tested even for one step.
        trajectory = [[2 * j - m + 1 for j in range(m)]]
        for _ in range(5):
            trajectory.append(step(trajectory[-1]))
        for t in range(1, 7):
            slices = [[x * mass ** (t - 1 - i) for x in trajectory[i]]
                      for i in range(t)] + [[0] * m]
            cost = sum(w * (f[row[j]] - slices[(i + 1) % (t + 1)][j])**2
                       for w, row in zip(weights, shift)
                       for i, f in enumerate(slices) for j in range(m))
            assert cost == 2 * mass * sum(x*x for x in slices[0])
    print(f"S_{n} supports, weights, converse and cyclic energy passed")


def packets(n):
    group = tuple(permutations(range(n)))
    rho = group[0][1:] + (0,)
    moves = []
    for bits in product(range(2), repeat=n//2):
        sigma = tuple(i ^ bits[i//2] for i in range(n))
        moves.append(mul(sigma, rho))
    for a in subsets(moves):
        if 2 * len(a) <= len(moves):
            continue
        relative = {mul(x, inv(y)) for x, y in product(a, repeat=2)}
        assert all(swap(n, j, j + 1) in relative for j in range(0, n, 2))
        g = next(iter(a))
        shifted = {mul(inv(g), mul(t, g)) for t in relative}
        assert all(swap(n, j, j + 1) in relative | shifted for j in range(n - 1))
        if n <= 4 or len(a) == len(moves):
            horizon = distances(group, a, signed=True, limit=2 * n * (n - 1))
            assert len(horizon) == len(group)
    print(f"S_{n} random matching example passed")


if __name__ == "__main__":
    for size in (2, 3):
        small(size)
    for size in (4, 6):
        packets(size)
