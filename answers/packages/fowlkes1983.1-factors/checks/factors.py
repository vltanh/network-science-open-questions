"""Compute exact factors at a fixed cut or along binary merge sequences."""

from bisect import bisect_left, insort
from collections import Counter
from fractions import Fraction
from heapq import heapify, heappop, heappush, merge
from typing import NamedTuple


def pairs(n):
    return n * (n - 1)


def bonus(x):
    return max(0, x // 3 - int(x % 3 != 0))


class Histogram:
    """Maintain the ordered sizes with positive frequencies."""

    def __init__(self, sizes):
        self.freq = Counter(sizes)
        if not self.freq or min(self.freq) <= 0:
            raise ValueError("cluster sizes must be positive")
        self.keys = sorted(self.freq)
        self.n = sum(x * c for x, c in self.freq.items())
        self.bonuses = sum(bonus(x) * c for x, c in self.freq.items())
        self.total = sum(pairs(x) * c for x, c in self.freq.items())

    def _change(self, x, step):
        if self.freq[x] == 0:
            insort(self.keys, x)
        self.freq[x] += step
        if self.freq[x] == 0:
            self.keys.pop(bisect_left(self.keys, x))
            del self.freq[x]
        self.bonuses += step * bonus(x)
        self.total += step * pairs(x)

    def join(self, x, y):
        self._change(x, -1)
        self._change(y, -1)
        self._change(x + y, 1)

    def extra(self, t):
        if t == 2:
            return -self.freq[3]
        if t == 3:
            return self.bonuses
        if t == 4:
            return -2 * self.freq[6]
        return -bonus(t) * self.freq[t] if t >= 7 else 0


def bounds(left, right):
    """Return the profile U and the scaled envelope 3W."""
    if left.n != right.n:
        raise ValueError("unequal totals")
    a = left.n - left.freq[1]
    b = right.n - right.freq[1]
    last = 1
    profile = scaled = 0
    for t in merge(left.keys, right.keys, (2, 3, 4)):
        if t <= last:
            continue
        plain = (t - last - 1) * min(a, b)
        profile += plain + min(a, b)
        scaled += 3 * plain + min(3 * a + left.extra(t), 3 * b + right.extra(t))
        last = t
        a -= t * left.freq[t]
        b -= t * right.freq[t]
    return profile, scaled


class Cut(NamedTuple):
    common: int
    left: int
    right: int
    profile: int
    scaled: int

    @property
    def ceiling(self):
        return min(self.profile, Fraction(self.scaled, 3))

    def factors(self):
        """Return the squared topology factor and the labeling factor."""
        if not self.left * self.right:
            raise ValueError("the normalization has zero denominator")
        z = Fraction(self.ceiling)
        return z**2 / (self.left * self.right), self.common / z


def compare(labels, other):
    """Iterate over identifiers of both clusterings in a common leaf order."""
    counts = Counter(zip(labels, other, strict=True))
    left, right = Counter(), Counter()
    for (i, j), v in counts.items():
        left[i] += v
        right[j] += v
    p = Histogram(left.values())
    q = Histogram(right.values())
    return Cut(sum(map(pairs, counts.values())), p.total, q.total, *bounds(p, q))


def greedy(p, q):
    """Return positive (row, column, mass) entries."""
    a = [(-v, i) for i, v in enumerate(p)]
    b = [(-v, i) for i, v in enumerate(q)]
    if not a or not b or max(a)[0] >= 0 or max(b)[0] >= 0:
        raise ValueError("cluster sizes must be positive")
    heapify(a)
    heapify(b)
    out = []
    while a and b:
        x, i = heappop(a)
        y, j = heappop(b)
        z = -max(x, y)
        out.append((i, j, z))
        if x + z < 0:
            heappush(a, (x + z, i))
        if y + z < 0:
            heappush(b, (y + z, j))
    if a or b:
        raise ValueError("unequal totals")
    return out


class Side:
    def __init__(self, n):
        self.active = {i: i for i in range(n)}
        self.table = [{i: 1} for i in range(n)]
        self.sizes = [1] * n
        self.hist = Histogram(self.sizes)

    def join(self, children, parent, other):
        i, j = children
        if i == j or i not in self.active or j not in self.active:
            raise ValueError("merge must join distinct active nodes")
        a = self.active.pop(i)
        b = self.active.pop(j)
        if self.sizes[a] < self.sizes[b]:
            a, b = b, a
        self.active[parent] = a
        self.hist.join(self.sizes[a], self.sizes[b])
        self.sizes[a] += self.sizes[b]
        gain = 0
        for col, y in self.table[b].items():
            x = self.table[a].get(col, 0)
            gain += 2 * x * y
            self.table[a][col] = x + y
            del other.table[col][b]
            other.table[col][a] = x + y
        self.table[b] = {}
        return gain


def curve(n, first, second):
    """Yield (k, Cut) after each joint merge. Leaves are 0,...,n-1.

    The parent in the merge with zero-based index j has id n+j on its side.
    """
    if n <= 0:
        raise ValueError("empty dendrogram")
    a, b = Side(n), Side(n)
    common = 0
    for j, ac, bc in zip(range(n - 1), first, second, strict=True):
        common += a.join(ac, n + j, b)
        common += b.join(bc, n + j, a)
        yield n - j - 1, Cut(common, a.hist.total, b.hist.total, *bounds(a.hist, b.hist))
