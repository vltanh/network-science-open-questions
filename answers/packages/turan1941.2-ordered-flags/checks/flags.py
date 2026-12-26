"""Finite checks of weighted extension counts, orderings, charts and parameters."""

from collections import Counter, defaultdict
from functools import cache
from itertools import permutations, product
from math import prod
from random import Random


def dot(a, b, q):
    return sum(x * y for x, y in zip(a, b)) % q


def affine(q, d, depth):
    """Use prime fields and enumerate spans and witnesses as sets."""
    vectors = tuple(product(range(q), repeat=d))
    zero = vectors[0]
    incidence = {a: {y for y in vectors if dot(a, y, q) == 1} for a in vectors}
    flags = [(b, a) for a in vectors for b in sorted(incidence[a])]
    assert len(flags) == (q**d - 1) * q**(d-1)
    exponent = 8 * q * (q-1).bit_length()

    @cache
    def constraint(points):
        span = {zero}
        for y in points:
            span = {tuple((i + z * j) % q for i, j in zip(x, y))
                    for x in span for z in range(q)}
        r = next(j for j in range(d+1) if len(span) == q**j)
        rows = [a for a in vectors if points <= incidence[a]]
        assert len(rows) in {0, q**(d-r)}
        section = span & incidence[rows[0]] if rows else set()
        assert all(section == span & incidence[a] for a in rows)
        assert q * len(section) <= q**r
        return r, rows, section

    def information(state):
        data = {y: constraint(s) for y, s in zip(vectors, state)}
        masses, tests = [], []
        for j in range(d):
            w = {y: 2**(d-r) if rows and r <= j else 0
                 for y, (r, rows, _) in data.items()}
            total = sum(w.values())
            assert total >= 2**d
            masses.append(total)
            hits = {a: sum(w[y] for y in incidence[a]) for a in vectors}
            variance = sum((q * x - total)**2 for x in hits.values())
            assert variance <= q**d * total * (q * max(w.values()) + 2*w[zero])
            poor = {a for a, x in hits.items() if 2*q*x <= total}
            popular = {b for b in vectors if
                       4*q*sum(w[y] for y in vectors if b in data[y][2]) >= total}
            assert len(poor) * total <= 8*q**(d+1)*2**d
            assert len(popular) <= 4*q**j
            tests.append((poor, popular))
        return data, masses, tests

    empty = (frozenset(),) * len(vectors)
    seen, layer = {empty}, {empty}
    for _ in range(depth):
        children = set()
        for state in layer:
            data, masses, tests = information(state)
            cost, counts = 0, Counter()
            for b, a in flags:
                r, rows, _ = data[b]
                if a not in rows:
                    continue
                child = tuple(s | {b} if y in incidence[a] else s
                              for y, s in zip(vectors, state))
                children.add(child)
                next_data = [constraint(s) for s in child]
                new = [sum(2**(d-k) for k, witnesses, _ in next_data if witnesses and k <= j)
                       for j in range(d)]
                assert all(y <= x for x, y in zip(masses, new))
                j = r
                while j < d and a not in tests[j][0] and b not in tests[j][1]:
                    assert 8*q*new[j] <= (8*q-1)*masses[j]
                    j += 1
                price = prod(new)**exponent
                assert price * q**(j-r) <= prod(masses)**exponent
                cost += price
                counts[r, j] += 1
            for (r, j), count in counts.items():
                assert count <= 8*2**d*q**(d+j-r)
            assert cost <= 8*2**d*(d+1)**2*q**d*prod(masses)**exponent
        layer = children - seen
        seen.update(layer)
        if not layer:
            break
    if q == d == 2:
        assert not layer

    def arc(left, right):
        b, a = left
        v, u = right
        return v in incidence[a] and b not in incidence[u]

    def check(sequence):
        classes = defaultdict(list)
        for i, (b, a) in enumerate(sequence):
            points = frozenset(v for v, u in sequence[:i+1] if b in incidence[u])
            r, rows, _ = constraint(points)
            assert a in rows
            bucket = classes[r]
            assert sum(b in incidence[u] for v, u in bucket) < q**(d-1)
            bucket.append((b, a))
        for r, bucket in classes.items():
            assert max(Counter(a for b, a in bucket).values()) <= q**(r-1)
            assert max(Counter(b for b, a in bucket).values()) <= q**(d-r)
            for p in range(len(bucket)):
                m = len(bucket) - p
                assert 21*p*m + 30*q*m <= 25*q**(2*d) + 30*q**d*m
        assert 18 * len(sequence) <= (65*d-94)*q**d

    def cliques(options, size):
        assert size <= d
        for flag in options:
            cliques([f for f in options if arc(flag, f)], size+1)

    if len(flags) <= 30:
        cliques(flags, 0)
    line = [(b, a) for b, a in flags if not any(b[1:])]
    assert len(line) == (q-1)*q**(d-1)
    assert all(not arc(x, y) for x in line for y in line)
    check(line)
    if q == d == 2:
        for k in range(len(flags)+1):
            for seq in permutations(flags, k):
                if all(not arc(x, y) for i, y in enumerate(seq) for x in seq[:i]):
                    check(seq)
    rng = Random(q*100+d)
    for _ in range(100):
        rng.shuffle(flags)
        independent = []
        for flag in flags:
            if not any(arc(f, flag) for f in independent):
                independent.append(flag)
        check(independent)


def projective(q, d):
    """Check every chart using representatives with first nonzero coordinate one."""
    vectors = tuple(product(range(q), repeat=d+1))
    points = [b for b in vectors[1:] if next(x for x in b if x) == 1]
    flags = [(b, a) for b in points for a in points if not dot(a, b, q)]
    coverage = Counter()
    for x in vectors[1:]:
        for h in vectors[1:]:
            if dot(h, x, q) != 1:
                continue
            images = {}
            # Restrictions to ker h have a unique extension vanishing on x.
            for b, a in flags:
                hb, ax = dot(h, b, q), dot(a, x, q)
                if hb and ax:
                    v = tuple((i-j*pow(hb, -1, q)) % q for i, j in zip(x, b))
                    u = tuple((i*pow(ax, -1, q)-j) % q for i, j in zip(a, h))
                    assert not dot(h, v, q) and not dot(u, x, q)
                    assert dot(u, v, q) == 1
                    images[b, a] = v, u
                    coverage[b, a] += 1
            assert len(images) == len(set(images.values())) == (q**d-1)*q**(d-1)
            for (_, a), (_, u) in images.items():
                for (b, _), (v, _) in images.items():
                    assert (dot(a, b, q) == 0) == (dot(u, v, q) == 1)
    assert all(coverage[f] == (q-1)*q**d*(q**d-q**(d-1)) for f in flags)


def arithmetic():
    d, m, t, n = 8, 27, 2**42, 2**199
    q = 2**m
    assert 8*q*m*d**2*(m+1) <= 12*t
    assert 4*n*2**12*8*2**d*(d+1)**2*q**d < t*(q**d-1)*q**(d-1)
    for d in range(2, 33):
        for k in range(90):
            for shift in (-1, 0, 1):
                t = d*2**k + shift
                ell = max(1, (t//d).bit_length()-1)
                j = 16*d*ell**2
                n = t**d // (2**(8*d)*(2*j)**(d-1))
                if t < 2*j:
                    assert n < t
                else:
                    m = (t//j).bit_length()-1
                    q = 2**m
                    assert 1 <= m <= ell and 16*q*m**2*d <= t
                    assert 2**(8*d)*n <= t*q**(d-1)


if __name__ == "__main__":
    for prime, dimension, depth in [(2, 2, 50), (2, 3, 3), (3, 2, 3)]:
        affine(prime, dimension, depth)
        projective(prime, dimension)
    arithmetic()
    print("Weighted extensions, rank classes, projective charts and arithmetic passed.")
