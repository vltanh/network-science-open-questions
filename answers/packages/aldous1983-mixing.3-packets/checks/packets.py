"""Finite checks of the packet calculations and the entropy comparison."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, cos, exp, factorial, fsum, isclose, log, pi, sqrt


def packet(n, cuts):
    """Image of each slot under reversal within packets, with gaps after slots."""
    start = 0
    image = []
    for end in sorted(cuts) + [n - 1]:
        image.extend(range(end, start - 1, -1))
        start = end + 1
    return tuple(image)


def compose(left, right):
    return tuple(left[j] for j in right)


def swap(n, i, j):
    image = list(range(n))
    image[i], image[j] = image[j], image[i]
    return tuple(image)


def cycle(n, i, j):
    return tuple(i if x == j else x + 1 if i <= x < j else x for x in range(n))


def cut_pairs(n):
    roles = Counter()
    for i, j in combinations(range(n), 2):
        shift = cycle(n, i, j)
        assert compose(cycle(n, i + 1, j), swap(n, i, j)) == shift
        outer = {i - 1, j} - {-1, n - 1}
        for b in range(i, j - 1):
            first, second = (frozenset(outer | {k}) for k in (b, b + 1))
            assert compose(packet(n, second), packet(n, first)) == shift
            roles.update([first, second])
        if n >= 32 and 4 * (j - i) < n:
            far = [z for z in range(n) if 4 * min(abs(z-i), abs(z-j)) >= n]
            assert 8 * len(far) >= n
    assert max(roles.values()) <= 2 * comb(5, 3)


def configurations(n, p):
    """Weights have the common denominator p.denominator ** (n-1)."""
    a, b = p.numerator, p.denominator - p.numerator
    for mask in range(1 << (n - 1)):
        cuts = {i for i in range(n - 1) if mask >> i & 1}
        yield cuts, packet(n, cuts), a ** len(cuts) * b ** (n - 1 - len(cuts))


def trajectory(n, p):
    q = 1 - p
    denom = p.denominator ** (n - 1)
    configs = list(configurations(n, p))
    assert sum(w for _, _, w in configs) == denom
    for i, j in combinations(range(n), 2):
        d = j - i
        signed = sum(w * (a[j] - a[i] - d) for _, a, w in configs)
        actual = sum(w * (abs(a[j] - a[i]) - d) for _, a, w in configs)
        assert signed <= 0
        assert F(actual - signed, denom) == 2 * d * q ** d
        change = sum(w * abs(abs(a[j] - a[i]) - d) for _, a, w in configs)
        assert change * p <= 4 * denom

    mode = [cos(pi * (x + 0.5) / n) for x in range(n)]
    ell = 2 * (1 - cos(pi / n))
    eigen = 1 - q * ell * (1 + q ** n) / (p ** 2 + q * ell)
    for i in range(n):
        observed = fsum(w * mode[a[i]] for _, a, w in configs) / denom
        assert isclose(observed, eigen * mode[i], abs_tol=2e-13)


def survivors(n, p):
    denom = p.denominator ** (n - 1)
    configs = list(configurations(n, p))
    start = tuple(range(n))
    tracked = {(start, tuple(range(n - 1))): 1}
    reversed_law = {start: 1}
    for t in range(1, 4):
        dest = Counter()
        law = Counter()
        for (state, live), mass in tracked.items():
            assert all(state[i] + 1 == state[i + 1] for i in live)
            for cuts, a, w in configs:
                physical = tuple(n - 1 - a[j] for j in state)
                active = tuple(i for i in live if state[i] not in cuts)
                dest[physical, active] += mass * w
        for state, mass in reversed_law.items():
            for _, a, w in configs:
                law[compose(a, state)] += mass * w
        tracked, reversed_law = dest, law
        counts, positions = Counter(), Counter()
        for (state, live), mass in tracked.items():
            counts[len(live)] += mass
            positions[tuple(n - 1 - j for j in state) if t % 2 else state] += mass
        assert positions == law
        survive = (1 - p) ** t
        for k in range(n):
            assert F(counts[k], denom ** t) == (
                comb(n-1, k) * survive ** k * (1-survive) ** (n-1-k)
            )

def entropy(law):
    return -fsum(p * log(p) for p in law.values() if p)


def push(law, image):
    # Here states list labels by slot. The tested exchanges are involutions.
    return {compose(deck, image): mass for deck, mass in law.items()}


def exchange(law, edges):
    n = len(next(iter(law)))
    for i, j in edges:
        flipped = push(law, swap(n, i, j))
        law = {d: (law.get(d, 0) + flipped.get(d, 0)) / 2
               for d in law.keys() | flipped.keys()}
    return law


def projected(law, i, j):
    first, second = Counter(), Counter()
    for deck, mass in law.items():
        suffix = deck[j+1:]
        first[suffix, deck[i]] += mass
        second[suffix, deck[j]] += mass
    return fsum((sqrt(first[key]) - sqrt(second[key])) ** 2
                for key in first.keys() | second.keys())


def matching_check(law):
    n = len(next(iter(law)))
    edges = [(0, 4), (1, 2), (3, 5)]
    base = entropy(law)
    gains = {}
    for mask in range(1 << len(edges)):
        sub = [e for k, e in enumerate(edges) if mask >> k & 1]
        gain = entropy(exchange(law, sub)) - base
        gains[mask] = gain
        assert gain + 1e-12 >= fsum(projected(law, i, j) for i, j in sub) / 4
    # These flags have different marginals and need not be independent.
    assert (gains[1] + gains[3] + gains[6]) / 3 + 1e-12 >= gains[7] / 3
    assert gains[7] <= gains[1] + gains[2] + gains[4] + 1e-12
    for mask in gains:
        for larger in gains:
            if mask & larger == mask:
                for e in (1, 2, 4):
                    if not e & larger:
                        assert gains[mask | e] - gains[mask] + 1e-12 >= (
                            gains[larger | e] - gains[larger]
                        )

    total = 0
    for j in range(n):
        suffix, extended = Counter(), Counter()
        for d, mass in law.items():
            suffix[d[j+1:]] += mass
            extended[d[j:]] += mass
        defect = log(j + 1) + entropy(suffix) - entropy(extended)
        total += defect
        cost = fsum(projected(law, i, j) for i in range(j))
        assert (j + 1) * defect <= (9 + 4 * log(j + 1)) * cost + 1e-12
    assert isclose(total, log(factorial(n)) - base, abs_tol=1e-12)

    # Compare a revealed matching after a single shuffle with its pullback.
    mixture = defaultdict(float)
    terms = []
    for _, a, w in configurations(n, F(2, 5)):
        prob = w / 5 ** (n - 1)
        transported = [(a[i], a[j]) for i, j in edges]
        terms.append(prob * entropy(exchange(law, transported)))
        for deck, mass in push(law, a).items():
            mixture[deck] += prob * mass
    assert fsum(terms) <= entropy(exchange(mixture, edges)) + 1e-12


def main():
    for n in range(4, 42):
        cut_pairs(n)
    for n in range(4, 11):
        for p in {F(1, 2), F(2, n), F(3, n + 2)}:
            trajectory(n, p)
            if n <= 6:
                survivors(n, p)
    decks = list(permutations(range(6)))
    matching_check({decks[0]: 1.0})
    matching_check({d: 1 / len(decks) for d in decks})
    even = [d for d in decks if sum(d[i] > d[j] for i, j in combinations(range(6), 2)) % 2 == 0]
    matching_check({d: 1 / len(even) for d in even})
    weights = {d: (7*d[0] + 2*d[2] + d[5]) % 11 for d in decks}
    total = sum(weights.values())
    matching_check({d: w / total for d, w in weights.items() if w})
    for denom in range(1, 24):
        for numerator in range(2 * denom, 30 * denom):
            k = F(numerator, denom)
            inside = k // 2
            assert 4 * inside >= k and 2 * inside <= k
            assert 2 * inside - k / 4 >= k / 4
    a = F(1, 10 ** 6)
    assert 16 * a <= F(1, 16 * 81 * 9 * 2)
    assert 6 * 48 <= a * F(5, 2) ** 24
    assert 6 * 48 * exp(-24) < a
    print("Packet identities, pair drift, cosine mode, contacts and entropy checks passed.")


if __name__ == "__main__":
    main()
