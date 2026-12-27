"""Finite warning gadgets with an eligible edge on the first sockets."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod


def missing(q, letters):
    return tuple(x for x in range(q) if x not in letters)


def centre(q, available):
    assert available
    return available[0] if len(available) == 1 else q


def robust(q, R, external):
    return (len(missing(q, external)) == 1
            and all(external.count(x) > R for x in set(external) if x < q))


def switch(q, R):
    """Keep the joint exterior data at each end while changing the colour coupling."""
    n = (q - 1) * (R + 1) + 1
    table = Counter()
    for letters in product(range(q + 1), repeat=n):
        available = missing(q, letters)
        if not available:
            continue
        c = centre(q, available)
        hit = robust(q, R, letters)
        # Different wildcard weights on different incoming sockets.
        mass = prod(i + 2 if x == q else 3 for i, x in enumerate(letters))
        table[c, hit] += mass
        if hit:
            for y in range(q):
                for i in range(n):
                    rest = letters[:i] + letters[i + 1 :]
                    assert missing(q, rest) == (c,)
                    if y != c:
                        assert missing(q, rest + (y,)) == (c,)
    prior = Counter()
    after = Counter()
    risk = 0
    for x, a in table.items():
        for y, b in table.items():
            p = a * b
            if x[0] != y[0] or x[0] == q:
                prior[x, y] = 7 * p
                after[x, y] = (5 if x[1] and y[1] else 7) * p
                if x[1] and y[1]:
                    risk += p
            elif x[1] and y[1]:
                after[x, y] = 2 * (q - 1) * p
    for j in (0, 1):
        def margin(t, j=j):
            result = Counter()
            for pair, weight in t.items():
                result[pair[j]] += weight
            return result
        assert margin(prior) == margin(after)
    assert risk > 0
    assert sum(p for (x, y), p in after.items() if x[0] == y[0] < q) == 2 * risk

    # Exponentiate the entropy difference multiplied by a common denominator.
    den = 7 * q * (q - 1)
    def entropy(t):
        return prod(Fraction(den, x)**x for x in t if x)
    first = [0 if x == y else 7 for x in range(q) for y in range(q)]
    second = [2 * (q - 1) if x == y else 5 for x in range(q) for y in range(q)]
    for t, coeffs in ((prior, first), (after, second)):
        for (x, y), value in zip(product(range(q), repeat=2), coeffs):
            assert t[(x, True), (y, True)] * q * (q - 1) == value * risk
    binary = Fraction(7, 2)**2 * Fraction(7, 5)**5
    assert entropy(second) / entropy(first) == (binary / (q - 1)**2)**(den // 7)
    print("Exact endpoint marginals and entropy increment passed for", (q, R))


@dataclass(frozen=True)
class Word:
    incoming: tuple
    outgoing: tuple
    free: tuple
    colour: int
    red: bool


def options(q, R, degree, candidate):
    for incoming in product(range(q + 1), repeat=degree):
        for red in range(1 + int(candidate)):
            letters = incoming[red:]
            free = missing(q, letters)
            if not free:
                continue
            c = centre(q, free)
            if red and (not robust(q, R, letters) or incoming[0] != c):
                continue
            outputs = (c,) if red else ()
            outputs += tuple(centre(q, missing(q, letters[:j] + letters[j + 1 :]))
                             for j in range(len(letters)))
            yield Word(incoming, outputs, free, c, bool(red))


def examples(q, R):
    # Two complete graphs on q vertices, with repeated edges and one cross edge.
    n = 2 * q
    edges = [(0, q)]
    for start in (0, q):
        for pair in combinations(range(start, start + q), 2):
            edges.extend([pair] * (R + 1))
    stars = [[i for i, e in enumerate(edges) if v in e] for v in range(n)]
    other = [[sum(edges[i]) - v for i in star] for v, star in enumerate(stars)]
    lookup = []
    for v in range(n):
        by_entering = defaultdict(list)
        for w in options(q, R, len(stars[v]), v in (0, q)):
            key = tuple((w.incoming[j], w.outgoing[j], w.red and i == 0)
                        for j, i in enumerate(stars[v]) if other[v][j] < v)
            by_entering[key].append(w)
        lookup.append(by_entering)

    def solutions(words):
        v = len(words)
        if v == n:
            yield words
            return
        key = []
        for j, i in enumerate(stars[v]):
            u = other[v][j]
            if u < v:
                s = stars[u].index(i)
                key.append((words[u].outgoing[s], words[u].incoming[s], words[u].red and i == 0))
        for w in lookup[v].get(tuple(key), ()):
            yield from solutions(words + (w,))

    cases = list(solutions(()))
    assert {w[0].red for w in cases} == {False, True}
    for words in cases:
        for i, (x, y) in enumerate(edges):
            u, v = words[x].colour, words[y].colour
            assert (u == v < q) == (i == 0 and words[0].red)
    activity = False
    for a, b in product(cases, repeat=2):
        changed = {v for v in range(n) if a[v].colour != b[v].colour}
        selected = {v: set() for v in changed}
        seeds = {v for v in changed if a[v].red or b[v].red}
        for first, second in ((a, b), (b, a)):
            for v in changed:
                if first[v].colour == q:
                    continue
                alt = next(x for x in second[v].free if x != first[v].colour)
                if first is a and first[v].incoming.count(alt) > R:
                    seeds.add(v)
                for j, i in enumerate(stars[v]):
                    if i == 0 and (a[0].red or b[0].red):
                        continue
                    if first[v].incoming[j] == alt:
                        assert other[v][j] in changed
                        selected[v].add(i)
        activity |= bool(seeds)
        for v, edges_out in selected.items():
            assert edges_out
            assert v not in seeds or len(edges_out) >= R + 1
            for i in edges_out:
                assert selected[sum(edges[i]) - v] - {i}
        internal = sum(x in changed and y in changed for x, y in edges)
        assert 2 * internal >= 2 * len(changed) + (R - 1) * len(seeds)
    assert activity
    print("Ordered pairs of warning assignments passed for", (q, R))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    switch(3, 2)
    switch(4, 1)
    examples(2, 1)
    examples(2, 2)
    examples(3, 2)
