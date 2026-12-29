"""Integer checks for the colored sign embedding and the auxiliary zero pattern."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import ceil, log
from random import Random


def pair(i, j):
    return (i, j) if i < j else (j, i)


def graphs(n):
    pairs = list(combinations(range(n), 2))
    for mask in range(1 << len(pairs)):
        yield {e for j, e in enumerate(pairs) if mask & (1 << j)}


def gap(edges, x, y):
    return 0 if x == y else 1 if pair(x, y) in edges else 2


def color(n, edges, limit):
    remaining = set(range(n))
    blocks = []
    while remaining:
        group = []
        candidates = remaining.copy()
        while candidates and len(group) < limit:
            x = min(candidates, key=lambda v: (sum(pair(v, w) in edges
                                                    for w in candidates), v))
            group.append(x)
            candidates = {y for y in candidates if x != y and pair(x, y) not in edges}
        remaining.difference_update(group)
        blocks.append(group)
    return blocks


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


@lru_cache(None)
def signs(k):
    rng = Random(1995 + k)
    r = ceil(150 * log(k + 1))
    for _ in range(100):
        book = [tuple(rng.choice((-1, 1)) for _ in range(r)) for _ in range(k)]
        if all(5 * abs(dot(a, b)) <= r for a, b in combinations(book, 2)):
            return book
    raise RuntimeError("Sign code search failed")


def verify(n, edges, blocks):
    book = signs(max(map(len, blocks)))
    r = len(book[0])
    color_of, sign = {}, {}
    for k, block in enumerate(blocks):
        for x, row in zip(block, book):
            color_of[x], sign[x] = k, row
    assert set(color_of) == set(range(n))
    assert all(color_of[x] != color_of[y] for x, y in edges)
    # All coordinates below have been multiplied by 4r.
    peak = [[5*dot(sign[x], sign[u]) - r if color_of[x] == color_of[u] else 0
             for x in range(n)] for u in range(n)]
    for u, row in enumerate(peak):
        for x, value in enumerate(row):
            assert value == 4*r if u == x else -2*r <= value <= 0
    cross = [(u, v) for u, v in combinations(range(n), 2)
             if (u, v) not in edges and color_of[u] != color_of[v]]
    # Reversing the pair negates its coordinate and leaves distances unchanged.
    def point(x):
        result = [4*r*t if color_of[x] == k else 0
                  for k in range(len(blocks)) for t in sign[x]]
        result.extend(peak[u][x] - peak[v][x] for u, v in cross)
        return result

    points = [point(x) for x in range(n)]
    for x, y in combinations(range(n), 2):
        actual = max(abs(a-b) for a, b in zip(points[x], points[y]))
        assert actual == 4*r*gap(edges, x, y)


def auxiliary():
    # Pair i has endpoints 2i and 2i+1. Count every retention and zero mask.
    observed = Counter()
    for edges in graphs(6):
        kept = tuple(i for i in range(3) if (2*i, 2*i+1) not in edges)
        zero = []
        for i, j in combinations(kept, 2):
            u, v, w, z = 2*i, 2*i+1, 2*j, 2*j+1
            if {(u, w), (v, w), (u, z)} <= edges:
                zero.append((i, j))
                assert gap(edges, w, u) == gap(edges, w, v) == 1
                assert gap(edges, u, w) == gap(edges, u, z) == 1
        observed[kept, tuple(zero)] += 1
    for keep_flags in product((0, 1), repeat=3):
        kept = tuple(i for i, bit in enumerate(keep_flags) if bit)
        indices = list(combinations(kept, 2))
        for bits in product((0, 1), repeat=len(indices)):
            zero = tuple(e for e, bit in zip(indices, bits) if bit)
            # At p=1/2 a triple succeeds in one of its eight settings.
            expected = 2**(12 - 3*len(indices)) * 7**(len(indices) - len(zero))
            assert observed[kept, zero] == expected


if __name__ == "__main__":
    auxiliary()
    for n in range(1, 6):
        for edges in graphs(n):
            verify(n, edges, color(n, edges, n))
    rng = Random(860)
    for p in (0.0, 0.1, 0.5, 0.9, 1.0):
        edges = {e for e in combinations(range(28), 2) if rng.random() < p}
        verify(28, edges, color(28, edges, 6))
    print("Distances and joint zero-pattern frequencies passed.")
