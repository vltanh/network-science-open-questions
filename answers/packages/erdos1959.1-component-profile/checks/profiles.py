"""Check exact profile counts, saddle identities and critical tree intensities."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, exp, factorial, fsum, lgamma, log, log1p, pi, prod


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@cache
def connected(n, m):
    """Subtract the possibilities for a proper component of label zero."""
    return choose(comb(n, 2), m) - sum(
        comb(n - 1, k - 1) * connected(k, e) * choose(comb(n - k, 2), m - e)
        for k in range(1, n)
        for e in range(k - 1, min(comb(k, 2), m) + 1)
    )


def profiles(n, minimum=(1, 0)):
    """Enumerate all feasible unordered lists, independently of the edge set."""
    if n == 0:
        yield ()
        return
    for k in range(minimum[0], n + 1):
        for e in range(k - 1, comb(k, 2) + 1):
            if (k, e) >= minimum:
                for tail in profiles(n - k, (k, e)):
                    yield ((k, e),) + tail


def count(n, profile):
    numerator = factorial(n) * prod(connected(k, e) for k, e in profile)
    denominator = prod(factorial(k) for k, _ in profile) * prod(
        factorial(r) for r in Counter(profile).values()
    )
    result, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return result


def inspect(n, edges):
    """Compute components by walking the graph without any counting formulas."""
    adjacent = [set() for _ in range(n)]
    for a, b in edges:
        adjacent[a].add(b)
        adjacent[b].add(a)
    unseen = set(range(n))
    result = []
    while unseen:
        queue = [unseen.pop()]
        k = degrees = 0
        while queue:
            v = queue.pop()
            k += 1
            degrees += len(adjacent[v])
            new = adjacent[v] & unseen
            queue.extend(new)
            unseen.difference_update(new)
        assert degrees % 2 == 0
        result.append((k, degrees // 2))
    return tuple(sorted(result))


def exact():
    for n in range(1, 7):
        possible = list(combinations(range(n), 2))
        counts = {p: count(n, p) for p in profiles(n)}
        for m in range(len(possible) + 1):
            actual = Counter(inspect(n, edges) for edges in combinations(possible, m))
            predicted = {p: c for p, c in counts.items() if sum(e for _, e in p) == m}
            assert predicted == actual
            total = comb(len(possible), m)
            assert sum(actual.values()) == total
            joint = Counter()
            for p, c in actual.items():
                largest = max(k for k, _ in p)
                joint[largest, len(p)] += c
                assert m - n + len(p) == sum(e - k + 1 for k, e in p)
            if n >= 2:
                b = Fraction(n * m, len(possible))
                if b < 1:
                    errors = sum(c for (_, k), c in joint.items() if k != n - m)
                    assert Fraction(errors, total) <= b**3 / (1 - b)
                large = sum(c for (k, _), c in joint.items() if k > 2)
                assert Fraction(large, total) <= n * b**2
            if (n, m) == (6, 3):
                assert joint == {(2, 3): 15, (3, 3): 180, (3, 4): 20, (4, 3): 240}
                print("G(6,3) counts by largest order and component count", dict(sorted(joint.items())))
    for k in range(2, 26):
        assert connected(k, k - 1) == k ** (k - 2)
        cycles = sum(Fraction(k**i, factorial(i)) for i in range(k - 2))
        assert connected(k, k) == Fraction(factorial(k), 2 * k) * cycles


def curvature(d, q):
    """Rational checks of the inverse, determinant and normalization identities."""
    p, t = 1 - q, d * q
    a, u = d * (1 + q), 1 + q - 2 * t
    f = q / ((1 + q) * u)
    xx = (a - 3 + 2 / a + (a - 2)**2 * f) / p + (t - 3 + 2 / t) / q
    xv = (-2 + 2 / a + (4 - 2 * a) * f) / p + (-2 + 2 / t) / q
    vv = (2 / a + 4 * f) / p + 2 / (t * q)
    det = xx * vv - xv**2
    assert det == 2 * (1 - t)**2 / (d * p**2 * q**3 * u)
    assert vv / det == q * p * (1 - 2 * t * p) / (1 - t)**2
    assert -xv / det == q * p * (t * (1 + p) - 1) / (1 - t)
    assert xx / det == q * p * (2 - t * (2 + p)) / 2
    z = d / 2
    y = z * (1 - q**2)
    assert det == z / (p * q * y * (z - y)) * (1 + q - a * q)**2 / ((1 + q)**2 - 2 * a * q)


def log_falling(n, k):
    return k * log(n) + fsum(log1p(-i / n) for i in range(k))


def tree_factorial(mesh, r):
    """Scale the exact expected number of ordered distinct trees at criticality."""
    n = mesh**3
    m = n // 2
    a = mesh**2
    k, b = r * a, r * (a - 1)
    N, outside = comb(n, 2), comb(n - k, 2)
    avoid = fsum(log1p((outside - N + b) / (N - b - i)) for i in range(m - b))
    return exp(
        log_falling(n, k) + log_falling(m, b) - log_falling(N, b)
        + avoid + r * ((a - 2) * log(a) - lgamma(a + 1) + log(a))
    )


def critical():
    for r in (1, 2):
        density = exp(-r**3 / 6) / (2 * pi)**(r / 2)
        values = [tree_factorial(mesh, r) for mesh in (16, 32, 64, 128)]
        errors = [abs(x / density - 1) for x in values]
        assert errors[-1] < 0.06 and errors[-1] < errors[0]
        print(f"Critical tree factorial intensity at {(1,) * r}: {values}, limit {density}")


if __name__ == "__main__":
    exact()
    for d, q in [("101/100", "49/50"), ("6/5", "1/2"), ("4", "1/10")]:
        curvature(Fraction(d), Fraction(q))
    critical()
