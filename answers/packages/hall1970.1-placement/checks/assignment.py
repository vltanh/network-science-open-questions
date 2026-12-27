"""Exact row and outer assignment certificates for rational input."""

from fractions import Fraction
from typing import NamedTuple


class Matching(NamedTuple):
    image: list[int]
    left: list[Fraction]
    right: list[Fraction]

    @property
    def value(self):
        return sum(self.left) + sum(self.right)


def maximum(cost):
    """Maximum weight bijection with dual prices, using alternating trees."""
    n = len(cost)
    if any(len(row) != n for row in cost):
        raise ValueError("expected a square matrix")
    rows = range(n)
    left = [max(row) for row in cost]
    right = [0] * n
    image = [-1] * n
    owner = [-1] * n
    for root in rows:
        tree = {root}
        unused = set(rows)
        parent = [root] * n
        slack = [left[root] + right[j] - cost[root][j] for j in rows]
        while True:
            end = min(unused, key=slack.__getitem__)
            step = slack[end]
            for i in tree:
                left[i] -= step
            for j in rows:
                if j in unused:
                    slack[j] -= step
                else:
                    right[j] += step
            unused.remove(end)
            i = owner[end]
            if i == -1:
                while end != -1:
                    i = parent[end]
                    image[i], owner[end], end = end, i, image[i]
                break
            tree.add(i)
            for j in unused:
                gap = left[i] + right[j] - cost[i][j]
                if gap < slack[j]:
                    slack[j], parent[j] = gap, i
    return Matching(image, left, right)


def certificate(n, entry):
    """Return outer and inner matchings for entry(a,b,x,y), fixing a at b."""
    inner = {}
    for a in range(n):
        for b in range(n):
            xs = [x for x in range(n) if x != a]
            ys = [y for y in range(n) if y != b]
            match = maximum([[entry(a, b, x, y) for y in ys] for x in xs])
            image = [ys[j] for j in match.image]
            image.insert(a, b)
            match.left.insert(a, entry(a, b, a, b))
            match.right.insert(b, 0)
            inner[a, b] = Matching(image, match.left, match.right)
    outer = maximum([[inner[a, b].value for b in range(n)] for a in range(n)])
    return outer, inner


def verify(n, entry, outer, inner):
    """Check feasibility and equality of primal and dual values at both levels."""
    indices = range(n)

    def check(match, cost, fixed=None):
        if sorted(match.image) != list(indices):
            raise ValueError("invalid permutation")
        if fixed and match.image[fixed[0]] != fixed[1]:
            raise ValueError("marked vertex misplaced")
        for x in indices:
            for y in indices:
                if fixed and (x == fixed[0]) != (y == fixed[1]):
                    continue
                gap = match.left[x] + match.right[y] - cost(x, y)
                if gap < 0 or (y == match.image[x] and gap != 0):
                    raise ValueError("dual feasibility or tightness failed")

    for a in indices:
        for b in indices:
            check(inner[a, b], lambda x, y: entry(a, b, x, y), (a, b))
    check(outer, lambda a, b: inner[a, b].value)
    return outer.value
