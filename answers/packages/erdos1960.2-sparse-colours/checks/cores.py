"""Terminal core weights, subset probabilities and retained order statistics."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, prod


class CoreCounts:
    def __init__(self, q):
        self.q = q
        self.hist = cache(self.hist)
        self.R = cache(self.R)

    def hist(self, h, counts, a):
        l = sum(counts)
        if a < 0 or a > h * l + comb(l, 2):
            return 0
        if not l:
            return int(not a)
        req = max(i for i, n in enumerate(counts) if n)
        others = list(counts)
        others[req] -= 1
        total = 0
        for chosen in product(*(range(n + 1) for n in others)):
            k = sum(chosen)
            if k > a or k + h < req:
                continue
            mult = prod(comb(n, i) for n, i in zip(others, chosen))
            child = others.copy()
            for i in range(1, self.q + 1):
                child[i] -= chosen[i]
                child[i - 1] += chosen[i]
            for roots in range(max(0, req - k), min(a - k, h) + 1):
                total += mult * comb(h, roots) * self.hist(h, tuple(child), a - k - roots)
        return total

    def C(self, h, l, a):
        return self.hist(h, (0,) * self.q + (l,), a)

    def R(self, h, l, b):
        return comb(h * l + comb(l, 2), b) - sum(
            comb(l, i) * self.C(h, i, t) * self.R(h + i, l - i, b - t)
            for i in range(1, l + 1)
            for t in range(b + 1)
        )

    def multiplicity(self, n, M, h, a):
        return comb(n, h) * self.C(0, h, a) * self.R(h, n - h, M - a)


def submasks(mask):
    child = mask
    while child:
        yield child
        child = (child - 1) & mask
    yield 0


def incidence(n, edges):
    return [sum(1 << i for i, e in enumerate(edges) if v in e) for v in range(n)]


def prune(n, q, h, mask, stars):
    """Keep the first h vertices protected."""
    remaining = set(range(h, n))
    while True:
        remove = [v for v in remaining if (stars[v] & mask).bit_count() < q]
        if not remove:
            return len(remaining), mask
        for v in remove:
            remaining.remove(v)
            mask &= ~stars[v]


def message_masks(n, q, length, mask, edges, stars):
    live = [s & mask for s in stars]
    for _ in range(length):
        nxt = [0] * n
        for i, e in enumerate(edges):
            if mask >> i & 1:
                for v in e:
                    if all(live[u] >> i & 1 for u in e if u != v):
                        nxt[v] |= 1 << i
        live = [
            sum(1 << i for i, e in enumerate(edges)
                if mask >> i & 1 and v in e and (nxt[v] & ~(1 << i)).bit_count() >= q - 1)
            for v in range(n)
        ]
        yield sum(1 << i for i, e in enumerate(edges)
                  if mask >> i & 1 and all(live[v] >> i & 1 for v in e))


def costs(n, q, edges):
    bad = {
        sum(1 << i for i, e in enumerate(edges) if len({c[v] for v in e}) == 1)
        for c in product(range(q), repeat=n) if c[0] == 0
    }
    return [
        min((mask & errors).bit_count() for errors in bad)
        for mask in range(2 ** len(edges))
    ]


def retention_check(n, q, k):
    edges = list(combinations(range(n), k))
    stars = incidence(n, edges)
    loss = costs(n, q, edges)
    for terminal in range(2 ** len(edges)):
        _, core = prune(n, q, 0, terminal, stars)
        for keep in message_masks(n, q, 3, terminal, edges, stars):
            assert keep & core == core and keep | terminal == terminal
            for prefix in submasks(terminal):
                assert loss[prefix] == loss[prefix & keep]
    print("Simultaneous cost retention passed for", (n, q, k))


def graph_check(n, q):
    counts = CoreCounts(q)
    for h in range(n + 1):
        l = n - h
        edges = [(x, y) for x, y in combinations(range(n), 2) if y >= h]
        stars = incidence(n, edges)
        minimum = Counter()
        empty = Counter()
        for mask in range(2 ** len(edges)):
            free, core = prune(n, q, h, mask, stars)
            a = mask.bit_count()
            if free == l:
                assert core == mask
                minimum[a] += 1
            if free == 0:
                assert core == 0
                empty[a] += 1
        for a in range(len(edges) + 1):
            assert minimum[a] == counts.C(h, l, a)
            assert empty[a] == counts.R(h, l, a)

    edges = list(combinations(range(n), 2))
    stars = incidence(n, edges)
    loss = costs(n, q, edges)
    N = len(edges)
    by_core = Counter()
    good = Counter()
    for mask, val in enumerate(loss):
        M = mask.bit_count()
        h, core = prune(n, q, 0, mask, stars)
        assert loss[core] == val
        by_core[M, h, core.bit_count()] += 1
        good[M] += int(val == 0)
    for M in range(N + 1):
        for h in range(n + 1):
            for a in range(M + 1):
                assert counts.multiplicity(n, M, h, a) == by_core[M, h, a]

    # Sum the hypergeometric mixture over each core on a fixed vertex set.
    joint = Counter()
    for h in range(n + 1):
        pairs = list(combinations(range(h), 2))
        stars = incidence(h, pairs)
        vals = costs(h, q, pairs) if h else [0]
        for F in range(2 ** len(pairs)):
            if not all((F & star).bit_count() >= q for star in stars):
                continue
            a = F.bit_count()
            passing = Counter(s.bit_count() for s in submasks(F) if not vals[s])
            for M in range(a, N + 1):
                weight = comb(n, h) * counts.R(h, n - h, M - a)
                if weight:
                    for i, number in passing.items():
                        for j in range(M - a + 1):
                            joint[M, i + j] += weight * number * comb(M - a, j)
    for M in range(N + 1):
        for m in range(M + 1):
            assert joint[M, m] == good[m] * comb(N - m, M - m)
    print("Exact core weights and conditional laws passed for", (n, q))


def ranks(limit):
    for M in range(1, limit + 1):
        for a in range(1, M + 1):
            counts = Counter()
            for chosen in combinations(range(1, M + 1), a):
                counts.update(enumerate(chosen, 1))
            for K in range(1, a + 1):
                first = second = 0
                for m in range(1, M + 1):
                    entry = comb(m - 1, K - 1) * comb(M - m, a - K)
                    assert entry == counts[K, m]
                    first += m * entry
                    second += m**2 * entry
                expected = Fraction(K * (M + 1), a + 1)
                variance = Fraction(K * (a - K + 1) * (M + 1) * (M - a),
                                    (a + 1)**2 * (a + 2))
                assert Fraction(first, comb(M, a)) == expected
                assert Fraction(second, comb(M, a)) == variance + expected**2
    print("Exact rank laws passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    graph_check(6, 2)
    graph_check(6, 3)
    graph_check(6, 4)
    retention_check(5, 3, 2)
    retention_check(5, 2, 3)
    ranks(16)
