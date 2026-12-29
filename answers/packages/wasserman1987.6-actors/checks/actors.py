"""Matched actor comparisons using rational arithmetic. Run directly for checks."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, gcd, prod


D = ((1, 0), (0, 1), (1, 1), (1, -1))


def dyad(x, i, j):
    return x[i][j], x[j][i]


def matches(x, i, j):
    """Each pair is oriented from the actor under comparison."""
    for k in range(len(x)):
        if k != i and k != j:
            yield dyad(x, i, k), dyad(x, j, k)
    yield dyad(x, i, j), dyad(x, j, i)


def signs(x, i, j):
    """Count observed signed differences, ignoring fixed orbits."""
    c = Counter()
    for (a, b), (s, t) in matches(x, i, j):
        if (a, b) != (s, t):
            c[a - s, b - t] += 1
    return c


def upper(n, k, z):
    """Binomial probability of at least k successes, given positive odds z."""
    z = F(z)
    return sum(comb(n, j) * z**j for j in range(k, n + 1)) / (1 + z)**n


@cache
def lower_bound(n, k, q, base):
    """Largest integer t for which the upper tail at odds base**t is below q."""
    q, base = F(q), F(base)
    if not (0 < q < 1 and base > 1 and 0 <= k <= n):
        raise ValueError("Invalid grid or counts")
    if not k:
        return None
    a, b = -1, 1
    while upper(n, k, base**a) >= q:
        a *= 2
    while upper(n, k, base**b) < q:
        b *= 2
    while b > a + 1:
        mid = (a + b) // 2
        if upper(n, k, base**mid) < q:
            a = mid
        else:
            b = mid
    return a


def bands(x, risk=F(1, 20), base=F(2), pairs=None):
    """Return (i, j, d, a) for each d dot (u_i - u_j) > a.

    The diagonal is ignored. Input pairs are fixed before seeing the data.
    """
    g = len(x)
    risk, base = F(risk), F(base)
    if not 0 < risk < 1 or base <= 1:
        raise ValueError("Use risk in (0,1) and base > 1")
    if any(len(row) != g or any(t not in (0, 1) for j, t in enumerate(row) if i != j)
           for i, row in enumerate(x)):
        raise ValueError("Expected square table with binary off-diagonal entries")
    pairs = list(combinations(range(g), 2) if pairs is None else pairs)
    if any(not 0 <= i < j < g for i, j in pairs):
        raise ValueError("Use pairs with 0 <= i < j < g")
    out = []
    for i, j in pairs:
        c = signs(x, i, j)
        for (a, b), k in c.items():
            n = k + c[-a, -b]
            out.append((i, j, (a, b), lower_bound(n, k, risk / (8 * len(pairs)), base)))
    return out


def feasible(rows, groups=None):
    """Fourier-Motzkin elimination for strict inequalities after block substitution.

    groups is a mapping of actors to proposed block labels. Absent keys are
    singletons. Tuple coefficients represent independent block coordinates.
    """
    rows = list(rows)
    eq = {}
    for i, j, d, t in rows:
        for actor in (i, j):
            name = (True, groups[actor]) if groups and actor in groups else (False, actor)
            eq[actor] = name
    index = {name: 2 * k for k, name in enumerate(dict.fromkeys(eq.values()))}
    dim = 2 * len(index)
    active = {}

    def insert(dest, a, t):
        s = gcd(*a) or 1
        key = tuple(v // s for v in a)
        t = F(t) / s
        dest[key] = max(dest.get(key, t), t)

    for i, j, d, t in rows:
        a = [0] * dim
        for k, m in enumerate(d):
            a[index[eq[i]] + k] += m
            a[index[eq[j]] + k] -= m
        insert(active, a, t)
    while active:
        if active.pop((0,) * dim, -1) >= 0:
            return False
        if not active:
            break
        p = Counter(k for a in active for k, v in enumerate(a) if v > 0)
        m = Counter(k for a in active for k, v in enumerate(a) if v < 0)
        k = min(p.keys() | m.keys(), key=lambda h: p[h] * m[h])
        next_rows = {a: t for a, t in active.items() if not a[k]}
        down = [(a, t) for a, t in active.items() if a[k] > 0]
        up = [(a, t) for a, t in active.items() if a[k] < 0]
        for a, t in down:
            for b, s in up:
                u, v = -b[k], a[k]
                insert(next_rows, [u * c + v * d for c, d in zip(a, b)], u * t + v * s)
        active = next_rows
    return True


def certified(rows, i, j, tolerance):
    """Whether every admissible contrast is within tolerance in max norm."""
    rows = list(rows)
    if tolerance < 0 or not feasible(rows):
        raise ValueError("Require a nonnegative tolerance and nonempty confidence region")
    return all(not feasible(rows + [(i, j, (s * a, s * b), tolerance)])
               for a, b in D[:2] for s in (-1, 1))


def check_fibres(states, sender, receiver):
    """Compare enumerated graph masses with normalized conditional weights."""
    g = len(sender)
    edges = list(combinations(range(g), 2))
    fibres = defaultdict(Counter)
    odds = {}

    def z(i, j, d):
        return (F(sender[i], sender[j])**d[0] * F(receiver[i], receiver[j])**d[1])

    for sample in product(states, repeat=len(edges)):
        x = [[None] * g for _ in range(g)]
        w = 1
        for (i, j), (a, b) in zip(edges, sample):
            x[i][j], x[j][i] = a, b
            w *= (2 * sender[i] * receiver[j])**a * (2 * sender[j] * receiver[i])**b
            w *= 3**(a * b)
        for i, j in edges:
            orbit = tuple(tuple(sorted(pair)) for pair in matches(x, i, j))
            tag = i, j, orbit
            pattern = tuple((a - c, b - e) for (a, b), (c, e) in matches(x, i, j)
                            if (a, b) != (c, e))
            fibres[tag][pattern] += w
            c = signs(x, i, j)
            assert c == Counter(pattern)
            assert sum(a for a, _ in pattern) == sum(x[i][t] or 0 for t in range(g)) - sum(
                x[j][t] or 0 for t in range(g))
            assert sum(b for _, b in pattern) == sum(x[t][i] or 0 for t in range(g)) - sum(
                x[t][j] or 0 for t in range(g))
            for d in pattern:
                if (i, j, d) not in odds:
                    odds[i, j, d] = z(i, j, d)
    for (i, j, _), dist in fibres.items():
        total = sum(dist.values())
        for pattern, mass in dist.items():
            zs = [odds[i, j, d] for d in pattern]
            assert F(mass, total) == prod(t / (1 + t) for t in zs)


def check():
    check_fibres(list(product(range(2), repeat=2)), [1, 2, 3, 1], [2, 1, 4, 2])
    check_fibres([(0, 0), (0, 1), (1, 0)], [1, 4, 2], [5, 3, 2])
    q = F(1, 40)
    for n in range(13):
        for z in (F(1, 7), F(1), F(3), F(11, 5)):
            sums = [upper(n, k, z) for k in range(n + 2)]
            assert sum(sums[k] - sums[k + 1] for k in range(n + 1) if sums[k] < q) <= q
            for k in range(1, n + 1):
                for b in (F(2), F(5, 4)):
                    a = lower_bound(n, k, q, b)
                    assert upper(n, k, b**a) < q <= upper(n, k, b**(a + 1))
                    if sums[k] >= q:
                        assert b**a < z
    assert bands([[None]]) == []
    assert bands([[None, 0], [0, None]]) == []
    shared = bands([[None, 1], [0, None]])
    assert shared == [(0, 1, (1, -1), -8)]
    assert feasible(shared, {0: 0, 1: 0}) and not certified(shared, 0, 1, 100)
    box = [(i, i + 1, (s*a, s*b), -1) for i in (0, 1) for a, b in D[:2] for s in (-1, 1)]
    assert certified(box, 0, 1, 1) and certified(box, 1, 2, 1)
    assert not certified(box, 0, 2, 1)
    conflict = [(0, 1, D[0], 0), (1, 2, D[0], 0)]
    assert feasible(conflict) and not feasible(conflict, {0: 1, 2: 1})
    assert not feasible(conflict + [(2, 0, D[0], 0)])
    x = [[0] * 42 for _ in range(42)]
    for i in range(2, 42):
        if i < 22:
            x[i % 2][i] = 1
        else:
            x[i][i % 2] = 1
    local = bands(x, pairs=[(0, 1)])
    assert certified(local, 0, 1, 2) and not certified(local, 0, 1, F(19, 10))
    assert feasible(local, {0: 0, 1: 0})
    assert all(t == -4 for i, j, _, t in bands(x) if (i, j) == (0, 1))
    for i in range(2, 42):
        x[0][i], x[1][i] = 1, 0
    assert not feasible(bands(x, pairs=[(0, 1)]), {0: 0, 1: 0})
    print("Matched dyad checks passed.")


if __name__ == "__main__":
    check()
