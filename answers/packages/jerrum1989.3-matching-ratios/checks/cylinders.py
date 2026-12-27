"""Exact finite checks for fixed-boundary bipartite cylinders."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product


def bits(mask):
    while mask:
        i = mask & -mask
        yield i
        mask -= i


def connected_types(m):
    """Representatives under permutations within each of the given classes."""
    for b in range((m + 1) // 2, m + 1):
        edges = [(1 << i) | (1 << j) for i in range(b) for j in range(b, m)]
        seen = set()
        for mask in range(1 << len(edges)):
            if mask in seen or mask.bit_count() < m - 1:
                continue
            chosen = [edge for k, edge in enumerate(edges) if mask >> k & 1]
            reached = 1
            for _ in range(m - 1):
                for edge in chosen:
                    if edge & reached:
                        reached |= edge
            if reached != (1 << m) - 1:
                continue
            for x, y in product(permutations(range(b)), permutations(range(b, m))):
                perm = x + y
                image = 0
                for edge in chosen:
                    i, j = (perm[z.bit_length() - 1] for z in bits(edge))
                    image |= 1 << ((m - b) * i + j - b)
                seen.add(image)
            yield (1 << b) - 1, chosen


def direct(m, edges, layers):
    """Delete the least uncovered vertex and branch over its possible partners."""
    neighbor = {}
    for i in range(m * layers):
        v = 1 << i
        nbr = 0
        for edge in edges:
            s = edge << (i // m * m)
            if v & s:
                nbr |= s ^ v
        if i >= m:
            nbr |= v >> m
        if i < m * (layers - 1):
            nbr |= v << m
        neighbor[v] = nbr

    @cache
    def count(mask):
        if not mask:
            return 1
        v = mask & -mask
        return sum(count(mask ^ v ^ w) for w in bits(mask & neighbor[v]))

    full = (1 << (m * layers)) - 1
    answers = {
        (i, j): count(full ^ (1 << i) ^ (1 << j))
        for i, j in combinations(range(m * layers), 2)
    }
    z = count(full)
    count.cache_clear()
    return z, answers


def check(m, black, edges):
    states = range(1 << m)
    imbalance = 2 * black.bit_count() - m
    charge = [2 * (a & black).bit_count() - a.bit_count() for a in states]
    pairs = [a for a in states if charge[a] == 0 and a.bit_count() <= 2]
    degree = max(sum(bool(e & x) for e in edges) for x in bits((1 << m) - 1))

    def apply(f):
        # Complement the incoming set, then choose unused horizontal edges.
        g = f[::-1]
        for edge in edges:
            for a in states:
                if a & edge == edge:
                    g[a ^ edge] += g[a]
        return g

    def basis(a):
        return [int(a == s) for s in states]

    def insert(f, bit):
        return [f[a | bit] if (a & bit) == 0 else 0 for a in states]

    rows = [apply(basis(a)) for a in states]
    for a in states:
        r = apply(rows[a])
        assert r[a] > 0
        for c in states:
            assert rows[a][c] == rows[c][a]
            assert not rows[a][c] or (
                (a & c) == 0 and charge[a] + charge[c] == imbalance
            )
            if (a ^ c) in edges and charge[a] == charge[c]:
                assert r[c] > 0
    assert all(apply(rows[0])[a] > 0 for a in pairs)

    # Collatz--Wielandt intervals for the squared rates. The same vector
    # iteration computes a strictly positive test vector in every class.
    classes = {q: [i for i in states if charge[i] == q] for q in set(charge)}
    f = [1] * len(states)
    for _ in range(100):
        g = apply(apply(f))
        bounds = {}
        for q, ix in classes.items():
            ratios = [Fraction(g[i], f[i]) for i in ix]
            bounds[q] = (min(ratios), max(ratios))
        if all(
            bounds[q][0] ** 2 > bounds[q - 1][1] * bounds[q + 1][1]
            for q in range(min(classes) + 1, max(classes))
        ):
            break
        f = g
    else:
        raise AssertionError(("inconclusive bounds", m, black, edges))
    for q in classes:
        assert bounds[q][0] <= bounds[imbalance - q][1]
    if imbalance >= 2:
        assert bounds[0][1] < bounds[1][0]

    starts = [basis(0)]
    for _ in range(10):
        starts.append(apply(starts[-1]))
    for length in range(1, 5):
        if m * length % 2:
            continue
        z, answers = direct(m, edges, length)
        assert starts[length][0] == z
        for i in range(m * length):
            f = insert(starts[i // m + 1], 1 << (i % m))
            for j in range(i + 1, m * length):
                if j % m == 0:
                    f = apply(f)
                row = insert(f, 1 << (j % m))
                col = starts[length - j // m - 1]
                assert sum(a * b for a, b in zip(row, col)) == answers[i, j]
        if imbalance <= 1 and (length % 2 == 0 or starts[1][0]):
            f = [int(a in pairs) for a in states]
            for _ in range(length):
                f = apply(f)
            shift = sum(f[a] for a in pairs)
            assert max(answers.values()) <= shift <= starts[length + 4][0]
            assert starts[length + 4][0] <= z * (degree + 2) ** (
                m * (4 + length % 2)
            )


def star():
    """Exact integer recurrences for the leaf and empty states of K_{1,3}."""
    def apply(f):
        g = f[::-1]
        for edge in (9, 10, 12):
            for i in range(16):
                if (i & edge) == edge:
                    g[i ^ edge] += g[i]
        return g

    def diag(site):
        f = [int(k == site) for k in range(16)]
        vals = []
        for _ in range(100):
            vals.append(f[site])
            f = apply(apply(f))
        return vals

    a, b = diag(0), diag(1)
    assert a[:2] == [1, 4] and b[:2] == [1, 3]
    # The leaf diagonal has both the symmetric mode and its orthogonal complement.
    assert all(z == 5 * y - x for x, y, z in zip(a, a[1:], a[2:]))
    assert all(
        t == 9 * z - 20 * y + 9 * x - w
        for w, x, y, z, t in zip(b, b[1:], b[2:], b[3:], b[4:])
    )
    assert b[-1] > 10**7 * a[-1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    for m in range(1, 8):
        for black, edges in connected_types(m):
            check(m, black, edges)
    star()
    print("Cylinder checks passed.")
