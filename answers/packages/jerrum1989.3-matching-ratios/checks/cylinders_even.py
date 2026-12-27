"""Check the midpoint estimate by weighted enumeration."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random


def check(m, layers, random=None):
    height = 2 * len(layers)
    degree = 0
    adj = [[] for _ in range(m * height)]

    def edge(i, j, w):
        if w:
            adj[i].append((j, w))
            adj[j].append((i, w))

    for t, weights in enumerate(layers + layers[::-1]):
        width = [0] * m
        for (i, j), w in zip(combinations(range(m), 2), weights):
            edge(t * m + i, t * m + j, w)
            width[i] += w
            width[j] += w
        degree = max(degree, max(width))
        if t:
            for x in range(m):
                edge((t - 1) * m + x, t * m + x, 1)

    @cache
    def count(s):
        if not s:
            return 1
        i = (s & -s).bit_length() - 1
        return sum(w * count(s ^ (1 << i) ^ (1 << j)) for j, w in adj[i] if s >> j & 1)

    k = len(layers)
    b = [1, 1 + degree]
    while len(b) < k:
        b.append(degree * b[-1] + b[-2])
    occupied = (1 << (height * m)) - 1
    total = count(occupied)
    if random is None:
        sets = range(occupied + 1)
    else:
        sets = [random.randrange(occupied + 1) for _ in range(200)]
        sets.extend((1 << i) + (1 << j) for i, j in combinations(range(height * m), 2))
    for holes in sets:
        if holes.bit_count() % 2:
            continue
        bound = total
        for i in range(m * height):
            if holes >> i & 1:
                t = i // m
                bound *= b[min(abs(t - k), abs(t - k + 1))]
        assert count(occupied ^ holes) <= bound
    count.cache_clear()


if __name__ == "__main__":
    for m, k in [(2, 3), (3, 2), (4, 1)]:
        options = list(product([0, 1], repeat=m * (m - 1) // 2))
        for layers in product(options, repeat=k):
            check(m, layers)
    random = Random(20261227)
    for _ in range(30):
        m = random.randint(2, 5)
        k = random.randint(2, 4)
        layers = [[Fraction(random.randrange(5), random.randint(1, 4))
                   for _ in combinations(range(m), 2)] for _ in range(k)]
        check(m, layers, random)
    print("Midpoint checks passed.")
