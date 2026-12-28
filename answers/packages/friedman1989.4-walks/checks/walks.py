"""Exact checks for the principal walk polynomials. Run with Python 3.11 or later."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial


def word_count(d, k):
    return 2 * d * (2 * d - 1) ** (k - 1) if d else 0


def forms(d, depth):
    """Expose partial bijections on point names numbered by first visit."""
    rows = [Counter() for _ in range(depth + 1)]
    known = {}
    counts = [0] * d

    def walk(k, v, x, previous):
        if k and x == 0:
            rows[k][v, tuple(sorted(counts))] += 1
        if k == depth:
            return
        for letter in range(2 * d):
            if (letter ^ 1) == previous:
                continue
            if (letter, x) in known:
                walk(k + 1, v, known[letter, x], letter)
                continue
            for y in range(v + 1):
                if (letter ^ 1, y) in known:
                    continue
                known[letter, x] = y
                known[letter ^ 1, y] = x
                counts[letter // 2] += 1
                walk(k + 1, v + int(y == v), y, letter)
                counts[letter // 2] -= 1
                del known[letter ^ 1, y], known[letter, x]

    walk(0, 1, 0, -1)
    return rows


def direct(d, n, depth):
    """Enumerate full graphs and start points. An inverse step reuses the same arc."""
    perms = list(permutations(range(n)))
    total, complete, component = ([0] * (depth + 1) for _ in range(3))
    for generators in product(perms, repeat=d):
        steps = [[] for _ in range(n)]
        for j, sigma in enumerate(generators):
            for a, b in enumerate(sigma):
                bit = 1 << (j * n + a)
                steps[a].append((2 * j, b, bit))
                steps[b].append((2 * j + 1, a, bit))

        def walk(k, start, x, previous, visited, traversed):
            if k and x == start:
                total[k] += 1
                if traversed.bit_count() == d * visited.bit_count():
                    complete[k] += 1
                    if visited.bit_count() == n:
                        component[k] += 1
            if k == depth:
                return
            for letter, y, bit in steps[x]:
                if (letter ^ 1) != previous:
                    walk(k + 1, start, y, letter, visited | (1 << y), traversed | bit)

        for x in range(n):
            walk(0, x, x, -1, 1 << x, 0)
    return [[Fraction(value, factorial(n) ** d) for value in row]
            for row in (total, complete, component)]


def falling(n, v):
    return factorial(n) // factorial(n - v)


def expansion(v, a, order):
    """Integer coefficients in 1/n including the leading coincidence power."""
    start = sum(a) - v
    assert start >= 0
    out = [int(j == start) for j in range(order + 1)]
    for h in range(1, v):
        for j in range(order, 0, -1):
            out[j] -= h * out[j - 1]
    for count in a:
        for h in range(1, count):
            for j in range(1, order + 1):
                out[j] += h * out[j - 1]
    return out


def primitive_quotients(d, depth):
    """Count extra rank-one forms by cyclic root length and conjugating length."""
    q = 2 * d - 1
    cyclic = [0] + [q**k + d + (d - 1) * (-1) ** k for k in range(1, depth + 1)]
    out = [0] * (depth + 1)
    for k in range(1, depth + 1):
        for t in range((k - 1) // 2 + 1):
            core = k - 2 * t
            tails = 1 if not t else (2 * d - 2) * q ** (t - 1)
            out[k] += tails * sum(cyclic[j] for j in range(1, core + 1) if core % j == 0)
    return out


def compare(d, nmax, depth):
    rows = forms(d, depth)
    graphs = {n: direct(d, n, depth) for n in range(1, nmax + 1)}
    rank_one = primitive_quotients(d, depth)
    order = min((d - 1) * nmax, 5)
    for k in range(1, depth + 1):
        for n in range(1, nmax + 1):
            exact, sat = Fraction(), Fraction()
            for (v, a), count in rows[k].items():
                if v > n:
                    continue
                val = Fraction(count * falling(n, v))
                for j in a:
                    val /= falling(n, j)
                exact += val
                if sum(a) == d * v:
                    sat += val
            assert exact == graphs[n][0][k]
            assert sat == graphs[n][1][k]
            assert sat == sum(graphs[s][2][k] / comb(n, s) ** (d - 1)
                              for s in range(1, n + 1))

        trace, completed, restricted = ([0] * (order + 1) for _ in range(3))
        for (v, a), count in rows[k].items():
            target = completed if sum(a) == d * v else restricted
            for i, value in enumerate(expansion(v, a, order)):
                trace[i] += count * value
                target[i] += count * value

        assert trace[0] == rank_one[k]
        assert completed[d - 1] == sum((-1) ** (d - j) * comb(d, j) * word_count(j, k)
                                      for j in range(1, d + 1))
        for i in range(order + 1):
            covered = sum(
                graphs[s][2][k] * factorial(s) ** (d - 1) *
                expansion(s, [s] * d, order)[i]
                for s in range(1, i // (d - 1) + 1)
            )
            assert completed[i] == covered == trace[i] - restricted[i]
        print(f"d={d}, k={k}, incomplete coefficients",
              [str(Fraction(v, word_count(d, k))) for v in restricted])


def radial(d, steps):
    """Compare the uniform reduced word law and exponential moment bound."""
    q, z = 2 * d - 1, Fraction(3, 4)
    psi = (1 + (q * z + 1 / z) / (q + 1)) / 2
    words = Counter({(): 1})
    for t in range(steps + 1):
        by_length = Counter()
        for word, count in words.items():
            by_length[len(word)] += count
        assert sum(by_length.values()) == (4 * d) ** t
        for word, count in words.items():
            if word:
                assert by_length[len(word)] == count * word_count(d, len(word))
        assert sum(z**k * count for k, count in by_length.items()) <= (4 * d * psi) ** t
        if t == steps:
            return
        nxt = Counter()
        for word, count in words.items():
            nxt[word] += 2 * d * count
            for j in range(2 * d):
                target = word[:-1] if word and word[-1] == (j ^ 1) else word + (j,)
                nxt[target] += count
        words = nxt


if __name__ == "__main__":
    compare(d=2, nmax=4, depth=6)
    compare(d=3, nmax=3, depth=5)
    for generators in (2, 3, 4):
        radial(generators, 5)
    print("Exact exposure, component, rank-one and lazy-word checks passed.")
