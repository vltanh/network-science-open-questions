"""Finite exact checks for restart windows, marked returns and rounded budgets."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from verify import chains, multiply


def word_probability(pi, kernel, word, restarts):
    return prod(
        pi[v] if i == 0 or i in restarts else kernel[word[i - 1]][v]
        for i, v in enumerate(word)
    )


def round_budget(rows, q, delta):
    """Check the histogram obtained by minimizing the incremental squared error."""
    n = len(rows[0])
    error = (0,) * n
    histogram = defaultdict(int)
    for row in rows:
        skip = tuple(x + y for x, y in zip(error, row, strict=True))
        take = tuple(x - y / q for x, y in zip(skip, row, strict=True))
        if sum(x * x for x in take) + delta / q < sum(x * x for x in skip):
            histogram[row] += 1
            error = take
        else:
            error = skip
    total = sum(histogram.values())
    assert total <= 2 * q * len(rows)
    assert sum(x * x for x in error) + total * delta / q <= 2 * delta * len(rows)
    for v in range(n):
        b = sum(count * row[v] for row, count in histogram.items()) / q
        assert error[v] == sum(row[v] for row in rows) - b


def check_law(pi, kernel, m, restarts, visited):
    states = range(len(pi))
    times = range(m)
    powers = {1: kernel, 2: multiply(kernel, kernel)}
    beta = Fraction(1, 2)
    forward, reverse = defaultdict(Fraction), defaultdict(Fraction)
    known, rounded = {}, set()
    mass = 0
    for word in product(states, repeat=m):
        prob = word_probability(pi, kernel, word, restarts)
        if not prob:
            continue
        mass += prob
        assert prob == word_probability(pi, kernel, word[::-1], {m - r for r in restarts})
        for cap in (1, 2):
            mark = tuple(word[i:].count(word[i]) <= cap for i in times)
            total = sum(
                mark[i] and word[i] == word[i - 2 * u]
                for i in times for u in range(i // 2 + 1)
            )
            assert total <= cap * m
        for u, matrix in powers.items():
            rows = [(0,) * len(pi)] * (2 * u)
            retained = []
            for i in range(2 * u, m):
                resets = [r for r in restarts if i - 2 * u < r <= i]
                cut = min(resets) if resets else i - u + 1
                raw = pi if resets else matrix[word[i - u]]
                p = tuple(x if x <= beta else 0 for x in raw)
                rows.append(p)
                key = u, i, word[:cut]
                assert known.setdefault(key, tuple(rows)) == tuple(rows)
                v = word[i]
                if raw[v] <= beta:
                    retained.append(i)
                for w in states:
                    y = int(w == v and raw[w] <= beta)
                    forward[key, w] += prob * (y - p[w])
                reverse[u, word[i:]] += prob * (raw[v] - int(word[i - 2 * u] == v))
                if resets:
                    visited.add("restart")
                if raw[v] > beta:
                    visited.add("discard")
                if i in retained:
                    visited.add("retain")
            for cap in (1, 2):
                kept = [word[i] for i in retained]
                diff = sum(min(cap, word.count(v)) - min(cap, kept.count(v)) for v in states)
                discarded = sum(
                    i not in retained and word[i:].count(word[i]) <= cap for i in times
                )
                assert 0 <= diff <= discarded
            if tuple(rows) not in rounded:
                rounded.add(tuple(rows))
                round_budget(rows, Fraction(2, 3), Fraction(3, 4))
    assert mass == 1
    assert all(x == 0 for x in forward.values())
    assert all(x == 0 for x in reverse.values())


def main():
    if not __debug__:
        raise RuntimeError("Run without Python optimization so assertions execute.")
    visited = set()
    examples = list(chains())
    examples.append(((Fraction(1, 2), Fraction(1, 2), 0), ((0, 1, 0), (1, 0, 0), (0, 1, 0))))
    for pi, kernel in examples:
        for boundary in (set(), {1}, {2, 4}, {1, 2, 3, 4}):
            check_law(pi, kernel, 5, boundary, visited)
    assert visited == {"restart", "discard", "retain"}
    print("Exact restart, forward and reverse prediction, mark and histogram checks passed.")


if __name__ == "__main__":
    main()
