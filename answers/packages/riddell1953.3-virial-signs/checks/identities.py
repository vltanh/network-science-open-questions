"""Small contact graphs, radial integrals and rational endpoint substitution."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb, prod


def components(nodes, edges):
    left = set(nodes)
    while left:
        cut = {left.pop()}
        while True:
            extra = {j for i, j in edges if i in cut and j in left}
            extra.update(i for i, j in edges if j in cut and i in left)
            if not extra:
                break
            cut.update(extra)
            left.difference_update(extra)
        yield cut


def is_block(n, edges):
    return all(len(list(components(set(range(n)) - {v}, edges))) == 1 for v in range(n))


def subset(mask, elements):
    return {v for i, v in enumerate(elements) if mask >> i & 1}


def spoke_rule(vertices, field, A, B):
    if len(vertices) == 1:
        return int(vertices <= A & B)
    degree = {j: sum(j in edge for edge in field) for j in vertices}
    if min(degree.values()) >= 2 or len(vertices) == 2:
        # At most four free vertices.
        return int(bool(A & vertices) and bool(B & vertices)) - len(vertices & A & B)
    ends = [{v} for v, d in degree.items() if d == 1]
    if len(ends) == 1:
        ends.append({v for v, d in degree.items() if d == 2})
    inner = vertices.difference(*ends)

    def hit(D):
        return int(not (D & inner) and all(S & D for S in ends))

    return (-1) ** len(ends) * (hit(A | B) - hit(A) - hit(B))


def diagrams():
    profiles = Counter()
    for n in range(2, 7):
        free = list(range(2, n))
        pairs = list(combinations(free, 2))
        spokes = [(root, x) for root in [0, 1] for x in free]
        for i in range(1 << len(pairs)):
            field = subset(i, pairs)
            parts = list(components(free, field))
            if len(parts) == 1:
                degrees = tuple(sorted(sum(v in e for e in field) for v in free))
                profiles[degrees] += 1
            # Signed spoke choices by deleting each vertex of the rooted graph.
            sums = []
            for j in range(1 << len(spokes)):
                chosen = subset(j, spokes)
                ok = is_block(n, {(0, 1)} | chosen | field)
                sums.append((-1) ** len(chosen) if ok else 0)
            # Zeta transform over available spokes.
            for bit in range(len(spokes)):
                for j in range(len(sums)):
                    if j >> bit & 1:
                        sums[j] += sums[j ^ (1 << bit)]
            for j, value in enumerate(sums):
                available = subset(j, spokes)
                A, B = [{y for x, y in available if x == r} for r in [0, 1]]
                assert value == prod(spoke_rule(C, field, A, B) for C in parts)

    assert profiles == {
        (0,): 1,
        (1, 1): 1,
        (1, 1, 2): 3,
        (2, 2, 2): 1,
        (1, 1, 2, 2): 12,
        (1, 1, 1, 3): 4,
        (1, 2, 2, 3): 12,
        (2, 2, 2, 2): 3,
        (2, 2, 3, 3): 6,
        (3, 3, 3, 3): 1,
    }
    pairs = list(combinations(range(4), 2))
    for mask in range(64):
        S = subset(mask, pairs)
        score = sum(
            (-1) ** j.bit_count()
            for j in range(64)
            if j & ~mask == 0 and is_block(4, subset(j, pairs))
        )
        cycle = all(sum(v in e for e in S) == 2 for v in range(4))
        assert score == int(cycle) - 2 * int(mask == 63)
    print("Spokes, connected profiles and cycle cancellation agree.")


# Integer weights in units of 1/24. Mark 01 and 02 (A) or 01 and 23 (D).
# The bits enumerate the remaining edges in lexicographic order.
COVERS = {
    (3, "A"): (1, {0: 24}),
    (4, "A"): (2, {4: 24}),
    (4, "D"): (2, {1: 12}),
    (5, "A"): (6, {10: 18, 24: 12, 136: 12}),
    (5, "D"): (5, {5: 3, 12: 9, 68: 6}),
    (6, "A"): (24, {52: 8, 164: 22, 224: 6, 1044: 12, 1104: 6, 3104: 12}),
    (6, "D"): (20, {73: 6, 266: 3, 268: 3, 296: 6, 328: 6, 4116: 9}),
}
PACKINGS = {
    4: {6: F(1)},
    5: {46: F(1, 4), 110: F(1, 4)},
    6: {222: F(1, 5), 876: F(1, 5), 4378: F(1, 5), 4392: F(1, 5), 5737: F(3, 5)},
}


def tree_covers():
    for (n, kind), (target, weights) in COVERS.items():
        marked = {(0, 1), (0, 2) if kind == "A" else (2, 3)}
        edges = sorted(set(combinations(range(n), 2)) - marked)
        size = 1 << len(edges)
        signs, trees = [], set()
        for mask in range(size):
            graph = marked | subset(mask, edges)
            signs.append((-1) ** len(graph) if is_block(n, graph) else 0)
            if len(graph) == n - 1 and len(list(components(range(n), graph))) == 1:
                trees.add(mask)
        for i in range(len(edges)):
            for mask in range(size):
                if mask >> i & 1:
                    signs[mask] += signs[mask ^ (1 << i)]

        def act(edge, p):
            return tuple(sorted((p[edge[0]], p[edge[1]])))

        group = [p for p in permutations(range(n)) if {act(e, p) for e in marked} == marked]

        def expand(data, group=group, size=size, edges=edges):
            output = {}
            for a, v in data.items():
                assert 0 <= a < size and v > 0
                orbit = {
                    sum(1 << edges.index(act(e, p)) for e in subset(a, edges)) for p in group
                }
                assert output.keys().isdisjoint(orbit)
                output.update(dict.fromkeys(orbit, v))
            return output

        w = expand(weights)
        y = {size - 1: F(1)} if kind == "A" else expand(PACKINGS[n])
        assert w.keys() <= trees
        assert sum(w.values()) == target * 24
        for mask, value in enumerate(signs):
            assert 24 * abs(value) <= sum(v for t, v in w.items() if not t & ~mask)
        for t in trees:
            assert sum(v for a, v in y.items() if not t & ~a) <= 1
        assert sum(v * abs(signs[a]) for a, v in y.items()) == target
    print("Tree covers and dual certificates agree.")


def weights(n):
    # Integrate the Lagrange cardinal polynomials at interior rational nodes.
    points = [F(j + 1, n + 1) for j in range(n)]
    for x in points:
        p = [F(1)]
        for y in points:
            if x == y:
                continue
            p = [(a - b * y) / (x - y) for a, b in zip([0] + p, p + [0])]
        yield x, sum(a / (j + 1) for j, a in enumerate(p))


RULE = tuple(weights(17))
assert all(sum(w * x**i for x, w in RULE) == F(1, i + 1) for i in range(17))


def integrate(l, u, fn):
    return (u - l) * sum(w * fn(l + (u - l) * x) for x, w in RULE)


def q(t):
    return (2 - t) ** 2 * (4 + t) / 16


def partial(r, l, u, f):
    return integrate(l, u, lambda t: 3 * t * (1 - (r - t) ** 2) * f(t) / (4 * r))


def ball(r, h, f):
    return integrate(0, 1 - r, lambda t: 3 * t * t * f(t)) + partial(r, 1 - r, h, f)


def radial():
    for r, _ in RULE:
        Q = ball(r, 1, q)
        assert Q == ((30 * (2 - r) - 18 * r**2 + 4 * r**3) / 128 + 9 * r**4 / 320 - r**6 / 2240)
        assert 2 * Q - ball(r, 1 + r, q) == (15 * (1 - r) + 2 * r**3) / 32
        t = r + 1
        assert partial(t, t - 1, 1, q) * 2240 * t == (
            t**7 - 63 * t**5 + 210 * t**4 + 315 * t**3 - 2037 * t**2 + 2240 * t - 324
        )
    for j, target in enumerate([F(1, 16), F(1957, 53760), F(38513, 1720320)]):

        def difference(t, j=j):
            b = integrate(1 - t, 1 + t, lambda u: u * q(u)) / (2 * t)
            return 3 * t * t * (b * q(t) ** j - (1 - t / 2) * ball(t, 1, lambda s: q(s) ** j))

        assert integrate(0, 1, difference) == -target

    def outer(f):
        return integrate(1, 2, lambda t: 3 * t * t * q(t) * f(t))

    assert outer(q) == F(2357, 26880)
    assert outer(lambda t: partial(t, 1, 2, q)) == F(2789, 71680)
    assert outer(lambda t: q(t) ** 2) == F(10477, 573440)
    assert outer(lambda t: partial(t, t - 1, 1, q)) == F(34439, 860160)
    print("Radial identities agree by exact polynomial integration.")


def renewal():
    # Radial overlap for the ball of radius x and both rearrangements.
    p = F(5, 16)

    def rearranged(x):
        s = x**3

        def kernel(r):
            return 3 * r**2 * s * q(r / x)

        g = s**2 - integrate(0, 1, kernel)
        e = p * g - integrate(1, 2, lambda r: q(r) * kernel(r))
        return g, e

    g1, e1 = rearranged(F(1))
    assert g1 == F(17, 32)
    for t, _ in RULE:
        x = 1 + t
        s = x**3
        g, e = rearranged(x)
        assert g == s**2 - s + F(9, 16) * x**2 - F(1, 32)
        assert (
            e - e1 == p * (s**2 - 1) - F(27, 32) * (s - 1) + F(6291, 8960) * (x**2 - 1)
        )

    def polynomials(y):
        x = F(19, 16) + y
        s = x**3
        g, e = rearranged(x)
        return (
            e - e1 - F(3, 16) * (s**2 - F(351, 256)) - (F(".08") - y) ** 2,
            g - g1
            - F("2.208") * (s - 1)
            - F(".84") * (s - F(15, 8))
            - (F(".198") - F("4.1") * y - F("3.5") * y**2) ** 2,
            g * (2 * g - s**2)
            - s * (F(".144") + F("1.8") * (s - 1) + F("2.3") * (s - F("1.83")))
            - (F(".41") - F("7.9") * y) ** 2,
        )

    # Recover the coefficients in the power basis from the integer nodes.
    for values in zip(*(polynomials(i) for i in range(13))):
        result = [F(0)] * 13
        for i, a in enumerate(values):
            poly = [a]
            for j in range(13):
                if i != j:
                    poly = [(u - j * v) / (i - j) for u, v in zip([0] + poly, poly + [0])]
            result = [u + v for u, v in zip(result, poly)]
        assert min(result) >= 0
    s3 = F(17, 64) - F(2357, 53760)
    assert s3 >= F(".83") * F(17, 64)
    assert F(19, 96) + F(".2869565") / 6 - s3 < F(".024")
    disk = integrate(0, F(".7"), lambda z: (F(".42") - F(".6") * z * z) ** 2)
    assert 3 - 3 * p + F(3, 2) * disk > 1 + F(7, 6)

    w = [0, 1000000, 265625, 245730, 287370, 375700]
    d = [1000000]
    r = F(16, 25)
    for j in range(1, 20):
        if j > 5:
            w.append((70 * w[-1] + 16 * w[-2] + 7 * w[-3]) // 80)
        if j < 19:
            d.append(sum(w[i] * d[j - i] for i in range(1, j + 1)) // 1000000)
    assert sum(v * r**i for i, v in enumerate(w)) > 1000300
    assert min(v * r**i for i, v in enumerate(d)) > 438000
    print("Level estimates and Mayer recurrence agree.")


def substitution():
    p = F(5, 16)
    yl, yh = F(".079178"), F(".079185")
    rl, rh = F(".020552"), F(".020559")

    def J(a, y, h):
        return 3 * (F(a) - 2 * F(2357, 26880)) - 3 * F(y) + 6 * (F(1957, 53760) + F(h))

    low = 3 * p / 8 + J(".148719", ".043304", ".003026") - 3 * rh
    high = p**3 + 3 * p / 8 - 2 * p * yl + J(".148735", ".043297", ".003114") - 2 * rl
    assert F(".082210") < low < high < F(".084412")
    assert F(".1096") < 4 * low / 3 < 4 * high / 3 < F(".1126")
    assert 2 * rl > p * yh
    assert (2 * rl - p * yh) ** 2 / yh - p * rh + rl**2 / yh > F(".002288")
    assert p * (p**3 - 3 * p * yl + 3 * rh) + 3 * p * F(".002310") < F(".007780")
    block = (
        12 * F(".015318")
        - F(3, 2) * F(".001048")
        - 8 * F(".007780")
        + 2 * F(".002288")
        - 24 * (F(".025378") - F(38513, 1720320) - 2 * F(".000983"))
    )
    cut = (
        -12 * (F(".065141") - 2 * F(2789, 71680))
        + 24 * (F(".067645") - 2 * F(34439, 860160))
        - 8 * (F(".035443") - 2 * F(10477, 573440))
        - 12 * F(".001032")
        + 24 * F(".001482")
        - 24 * F(13, 50) * (F(".043304") - F(1957, 53760) - F(".003026"))
    )
    assert block > F(".09998") and cut > -F(".13844")
    k = F(".045822")
    bound = 4 * p * F(".082210") + 3 * k**2 - 6 * p * p * k - 3 * p**4 + F(".09998") - F(".13844")
    assert 2 * bound / 3 > F(".01")
    print("Rational order-six lower bound", 2 * bound / 3)
    c3 = F(19, 96) + 2 * (p * p + F(1, 8) - yh) / 6
    c4 = 3 * c3 - F(3613, 8192) - 5 * F(".1126") / 64
    c5 = 4 * c4 - 79 * c3 / 16 + F(4497, 10240) + 3 * F(".01") / 80
    w = [1, F(17, 64), F(".24573"), F(".28737"), F(".3757")]
    assert c3 >= w[2] and c4 >= w[3] and c5 >= w[4]
    for n in range(3, 7):
        N = comb(n, 2)
        c = F(2 ** (n - 1) * (n - 1), prod(range(1, n + 1)))
        a = COVERS[n, "A"][0]
        b = COVERS[n, "D"][0] if n >= 4 else 0
        assert c * F(3, 2) * (n - 2) * N * a <= 480
        assert c * 3 * (comb(n, 3) * a + comb(n, 4) * b) <= 520
    d, s = F(1, 265), F(1, 210000)
    assert F(".01") * (1 - 5 * d) - 480 * s - 520 * (1 + d) ** 3 * d**2 > F(1, 30000)
    assert F(801, 800) ** 3 - 1 < d and d / 800 < s
    assert F(9, 8 * 1103) + F(3, 1097) < d
    assert F(9, 8 * 1103 * 1104) + F(3, 1097 * 1096) < s
    print("Diagonal estimates and stability constants agree.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    diagrams()
    tree_covers()
    radial()
    substitution()
    renewal()
