"""Exact small-net comparisons and numerical tests of the asymptotic formulas."""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import erfc, exp, expm1, log1p, pi, sqrt


def direct(degrees, seed=None):
    """Trace every labelled graph from vertex zero, then average over assignments."""
    n = len(degrees)
    m = sum(degrees)
    sums = [0] * (n + 1)
    final = Counter()
    assignments = {row for row in permutations(degrees) if seed is None or row[0] == seed}
    for row in assignments:
        for word in product(range(n), repeat=m):
            start = 0
            neighbours = []
            for degree in row:
                neighbours.append(set(word[start:start + degree]))
                start += degree
            seen = {0}
            frontier = {0}
            for t in range(n + 1):
                sums[t] += len(seen)
                frontier = set().union(*(neighbours[i] for i in frontier)) - seen
                seen.update(frontier)
            final[len(seen)] += 1
    size = len(assignments) * n**m
    return [Fraction(total, size) for total in sums], [
        Fraction(final[j], size) for j in range(1, n + 1)
    ]


def reduced(degrees):
    """Evaluate the target deletion identity on the reduced space of words."""
    n = len(degrees)
    m = sum(degrees)
    assignments = set(permutations(degrees))
    avoid = Fraction(n - 1, n)
    powers = [avoid**b for b in range(m + 1)]
    deficits = [0] * n
    for order in assignments:
        for word in product(range(n - 1), repeat=m):
            distinct = {0}
            sizes = [1]
            for destination in word:
                distinct.add(destination)
                sizes.append(len(distinct))
            x = 1
            for t in range(n):
                budget = sum(order[:x])
                deficits[t] += powers[budget]
                x = sizes[budget]
    normalizer = Fraction(n - 1, len(assignments) * (n - 1)**m)
    return [normalizer * deficit for deficit in deficits]


def law(degrees, fixed=True, number=Fraction, seed=None):
    """Final size by convolution with independent geometric waiting times.

    A tuple of degree multiplicities indexes rows of the probability table.
    Column b is surplus b after paying for the last discovery. With independent
    degrees the input multiplicities give the law on every draw.
    """
    n = len(degrees)
    values, initial = zip(*sorted(Counter(degrees).items()))
    active = {initial: [number(1)]}
    zero = number(0)
    probabilities = []
    for j in range(1, n + 1):
        live = sum(sum(row) for row in active.values())
        if j == n:
            probabilities.append(live)
            break
        table = {}
        for counts, row in active.items():
            for k, (degree, count) in enumerate(zip(values, counts)):
                if not count:
                    continue
                if j == 1 and seed is not None:
                    if degree != seed:
                        continue
                    share = number(1)
                else:
                    share = number(count) / sum(counts)
                key = counts
                if fixed:
                    key = counts[:k] + (count - 1,) + counts[k + 1:]
                pending = table.setdefault(key, [])
                pending.extend([zero] * (len(row) + degree - 1 - len(pending)))
                for b, mass in enumerate(row, start=degree - 1):
                    if b >= 0:
                        pending[b] += share * mass
        # If j vertices are known, failure probability on each line is j/n.
        p = number(j) / n
        for pending in table.values():
            tail = zero
            for b in range(len(pending) - 1, -1, -1):
                tail = (1 - p) * pending[b] + p * tail
                pending[b] = tail
        active = {key: row for key, row in table.items() if row}
        probabilities.append(live - sum(sum(row) for row in active.values()))
    return probabilities


def expectation(probabilities):
    return sum(j * p for j, p in enumerate(probabilities, start=1))


def check_small():
    for n in range(2, 5):
        for degrees in combinations_with_replacement(range(4), n):
            if sum(degrees) > 5 and degrees != (2,) * n:
                continue
            means, final = direct(degrees)
            assert law(degrees) == final, degrees
            if degrees[0] != degrees[-1]:
                for seed in set(degrees):
                    assert law(degrees, seed=seed) == direct(degrees, seed=seed)[1]
            assert [n - x for x in means[1:]] == reduced(degrees), degrees
            assert means[-1] == means[-2]
            assert means[-1] ** 2 <= 2 * n * (1 + sum(d > 1 for d in degrees)) ** 2
            for t, (x, y) in enumerate(zip(means, means[1:])):
                update = n - (n - 1) * (1 - 1 / n) ** (sum(degrees) * float(x) / n)
                assert float(y) <= update + 1e-12
                if t and sum(degrees):
                    assert float(y) < update
        for pair in ((0, 2), (1, 2)):
            degrees = (pair[0],) * (n - 1) + (pair[1],)
            weights = [Fraction(0)] * n
            for order in product(pair, repeat=n):
                probability = Fraction((n - 1)**order.count(pair[0]), n**n)
                for j, mass in enumerate(law(order)):
                    weights[j] += probability * mass
            assert law(degrees, fixed=False) == weights
    assert expectation(law((2, 2, 2, 2))) / 4 == Fraction(823, 1024)


def check_caps():
    for n in range(2, 7):
        for minimum in (0, 1):
            for cap in (2, 3):
                cases = {}
                for row in combinations_with_replacement(range(minimum, cap + 1), n):
                    cases.setdefault(sum(row), {})[row] = expectation(law(row))
                for total, scores in cases.items():
                    quotient, extra = divmod(total, n)
                    balanced = (quotient,) * (n - extra) + (quotient + 1,) * extra
                    full, remainder = divmod(total - n * minimum, cap - minimum)
                    middle = (minimum + remainder,) if remainder else ()
                    saturated = (minimum,) * (n - full - len(middle)) + middle + (cap,) * full
                    if minimum:
                        # For a distinguished seed, concentrate the total on the
                        # nonseeds for the minimum and on the seed for the maximum.
                        outcomes = {
                            (row, seed): expectation(law(row, seed=seed))
                            for row in scores for seed in set(row)
                        }
                        assert min(outcomes.values()) == outcomes[saturated, min(saturated)]
                        seed = min(cap, total - (n - 1))
                        base, extra = divmod(total - seed, n - 1)
                        rest = (base,) * (n - 1 - extra) + (base + 1,) * extra
                        assert max(outcomes.values()) == outcomes[rest + (seed,), seed]
                    for row, value in scores.items():
                        if row != balanced:
                            assert value < scores[balanced]
                        if row != saturated:
                            assert value > scores[saturated]


def root(a, n=None):
    """Positive solution for density a, optionally at finite population n."""
    low, high = 0.0, 1.0
    for _ in range(75):
        x = (low + high) / 2
        update = -expm1((1 + a * n * x) * log1p(-1 / n) if n else -a * x)
        if update > x:
            low = x
        else:
            high = x
    return low


def check_bias():
    for lo, hi, fixed in ((2, 2, True), (1, 2, True), (1, 2, False)):
        a = (lo + hi) / 2
        u = 0.5 if lo == 1 else 0
        v = (hi - lo)**2 / 4
        r = root(a)
        q = 1 - r
        d = 1 / q - a
        correction = r * ((1 - int(fixed) * r) * v / (2 * q**2 * d**3)
                          + int(fixed) * v / d**2 + u / (1 - u)**2)
        gap = (a * (1 + q) - 2) / (2 * q * d**2) + correction
        bias = r * (1 / (q * d)**2 - 1) / 2 + correction
        assert abs(bias - gap - (1 + a * r / 2) / d) < 1e-12
        errors = []
        for n in (100, 400):
            masses = law((lo, hi) * (n // 2), fixed=fixed, number=float)
            actual = expectation(masses)
            assert abs(sum(masses) - 1) < 1e-12
            value = n * root(a, n) - actual
            errors.append(max(abs(value - bias), abs(n * r - actual - gap)))
            model = "prescribed" if fixed else "independent"
            print(f"degrees {lo}, {hi}  {model:11s}  N={n}  bias={value:.6f}  "
                  f"leading term={bias:.6f}")
        assert errors[-1] < min(errors[0], 0.15)


def check_first_hub():
    # For N=m² and h=m the count of full hubs has critical scale with c=1.
    limit = sqrt(pi / 2) * exp(0.5) * erfc(1 / sqrt(2))
    for fixed in (False, True):
        errors = []
        for m in (20, 100, 500):
            n = m**2
            survival = 1.0
            hit = 0.0
            for j in range(1, n - m + 2):
                encounter = m / (n - j + 1 if fixed else n)
                hit += survival * encounter
                survival *= (1 - encounter) * (1 - j / n)
                if survival < 1e-16:
                    break
            errors.append(abs(hit - limit))
        assert errors[-1] < errors[1] < errors[0]
        assert errors[-1] < 0.002


if __name__ == "__main__":
    check_small()
    check_caps()
    check_first_hub()
    check_bias()
