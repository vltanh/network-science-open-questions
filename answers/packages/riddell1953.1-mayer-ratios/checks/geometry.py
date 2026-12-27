"""Integer and rational tests of the close-packing geometry and periodic contacts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd

ZERO = (0, 0, 0)
SCALE = (1, 3, 6)
# Integer coordinates represent (x, y sqrt(3), z sqrt(6)) / 6.
A = (6, 0, 0)
B = (3, 3, 0)
D = (3, 1, 0)
UP = (0, 0, 2)


def add(*points):
    return tuple(map(sum, zip(*points)))


def mul(c, p):
    return tuple(c * x for x in p)


def sub(p, q):
    return add(p, mul(-1, q))


def dot(p, q):
    return sum(x * y for x, y in zip(p, q))


def sq(p):
    return sum(t * x**2 for t, x in zip(SCALE, p))


def contact(p, q):
    return sq(sub(p, q)) == 36


def normal(u, v):
    a, b, c = u
    d, e, f = v
    w = (b * f - c * e, c * d - a * f, a * e - b * d)
    return tuple(x // gcd(*w) for x in w) if any(w) else ZERO


def facets(star):
    planes = set()
    for p, q, r in combinations(star, 3):
        n = normal(sub(p, q), sub(p, r))
        if dot(n, p) < 0:
            n = mul(-1, n)
        if n != ZERO and max(dot(n, x) for x in star) == dot(n, p):
            planes.add((n, dot(n, p)))
    for n, h in planes:
        face = frozenset(x for x in star if dot(n, x) == h)
        dist2 = F(h * h, 36) / sum(F(c * c, t) for c, t in zip(n, SCALE))
        assert dist2 == {3: F(2, 3), 4: F(1, 2)}[len(face)]
        yield face


def rank(rows):
    """Sparse elimination over the rationals."""
    echelon = {}
    for row in rows:
        while row:
            first = min(row)
            head = row[first]
            if first not in echelon:
                echelon[first] = {i: F(x, head) for i, x in row.items() if x}
                break
            for i, x in echelon[first].items():
                diff = row.get(i, 0) - x * head
                if diff:
                    row[i] = diff
                else:
                    row.pop(i, None)
    return len(echelon)


def length_row(i, j, step):
    return {
        (site, axis): sign * value * SCALE[axis]
        for site, sign in ((i, -1), (j, 1))
        for axis, value in enumerate(step)
        if value
    }


def check_star(down, up):
    shifts = {-1: -down, 0: 0, 1: up}
    sites = {
        add(mul(i, A), mul(j, B), mul(shifts[l], D), mul(l, UP))
        for i, j, l in product(range(-3, 4), range(-3, 4), shifts)
    }
    assert all(sq(p) in (0, 36) or sq(p) >= 72 for p in sites)
    star = {p for p in sites if sq(p) == 36}
    basal = {p for p in star if p[2] == 0}
    antipodal = {p for p in star if mul(-1, p) in star}
    cubic = down == up
    assert len(star) == 12 and len(basal) == 6
    assert antipodal == (star if cubic else basal)
    edges = [(p, q) for p, q in combinations(star, 2) if contact(p, q)]
    assert len(edges) == 24
    caps = Counter()
    hexagons = set()
    for p, q in edges:
        shared = {x for x in star if contact(x, p) and contact(x, q)}
        caps[len(shared)] += 1
        if len(shared) != 1:
            assert p in basal and q in basal
        ring = frozenset(mul(s, v) for v in (p, q, sub(p, q)) for s in (-1, 1))
        if ring <= star:
            hexagons.add(ring)
    assert caps == ({1: 24} if cubic else {0: 3, 1: 18, 2: 3})
    assert len(hexagons) == (4 if cubic else 1)
    assert frozenset(basal) in hexagons
    if cubic:
        for p in star:
            shared = [q for q in star if contact(p, q)]
            assert len(shared) == 4
            assert all(sq(sub(mul(2, q), p)) == 108 for q in shared)
            assert Counter(sq(sub(u, v)) for u, v in combinations(shared, 2)) == {
                36: 2,
                72: 2,
                108: 2,
            }

    faces = set(facets(star))
    assert Counter(map(len, faces)) == {3: 8, 4: 6}
    for p in star:
        assert Counter(len(face) for face in faces if p in face) == {3: 2, 4: 2}
    for face in faces:
        cell = set(face) | {ZERO}
        if len(face) == 4:
            twice = add(*face)
            assert all(c % 2 == 0 for c in twice)
            opposite = tuple(c // 2 for c in twice)
            assert sq(opposite) == 72 and opposite in sites
            assert all(contact(opposite, p) for p in face)
            cell.add(opposite)
        rows = [
            length_row(p, q, sub(q, p))
            for p, q in combinations(cell, 2)
            if contact(p, q)
        ]
        assert len(rows) == rank(rows) == 3 * len(cell) - 6


def torus_edges(n, word):
    h = len(word)
    assert sum(word) % 3 == 0
    for x, y, z in product(range(n), range(n), range(h)):
        sign = word[z]
        for a, b, dz in (
            (1, 0, 0),
            (0, 1, 0),
            (1, -1, 0),
            (0, 0, 1),
            (-sign, 0, 1),
            (0, -sign, 1),
        ):
            step = add(mul(a, A), mul(b, B), mul(dz * sign, D), mul(dz, UP))
            wrap = sum(word) // 3 if z + dz == h else 0
            target = ((x + a + wrap) % n, (y + b + wrap) % n, (z + dz) % h)
            yield (x, y, z), target, step


def check_torus(n, word):
    rows = []
    offsets = defaultdict(lambda: ZERO)
    for i, j, step in torus_edges(n, word):
        assert sq(step) == 36
        kind = "sloping" if step[2] else "basal"
        offsets[i, kind] = add(offsets[i, kind], step)
        offsets[j, kind] = sub(offsets[j, kind], step)
        rows.append(length_row(i, j, step))
    sites = n * n * len(word)
    assert len(rows) == 6 * sites and len(offsets) == 2 * sites
    assert set(offsets.values()) == {ZERO}
    assert rank(rows) == 3 * (sites - 1)


def verify():
    for old, new in product((-1, 1), repeat=2):
        check_star(old, new)
    for h in (3, 4, 5):
        for word in product((-1, 1), repeat=h):
            if sum(word) % 3 == 0:
                check_torus(3, word)
    for residue in (0, 1, 2):
        assert any((residue + i + j) % 3 == 0 for i, j in product((-1, 1), repeat=2))
    # Margins for translating occupants of a matching of small cubes.
    h = F(1, 1000)
    assert F(7, 4) ** 2 > 3 and 1 - F(7, 20) == F("0.65")
    assert 2 + 17 * h < 8 * F("0.65") and 480 * h < F(1, 2)
    print("Contact stars, cell incidences, rigidity ranks and shell margins verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    verify()
