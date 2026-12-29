"""Outward-rounded certificates for the terminal recurrence, using integer arithmetic."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import factorial, prod


def clique(k, offset=0):
    return tuple(combinations(range(offset, offset + k), 2))


def children(mask):
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit


def layers(edges):
    """Combine equivalent recurrences in increasing order of the missing edge count."""
    k = 1 + max(max(pair) for pair in edges)
    d = len(edges) * 2 // k
    assert len(set(edges)) == len(edges)
    assert all(0 <= x < y < k for x, y in edges)
    assert all(sum(v in pair for pair in edges) == d for v in range(k)) and d >= 3
    target = set(edges)
    classes, index = [(0, 0, 0, ())], {0: 0}
    for e in range(1, len(edges) + 1):
        seen = {}
        for subset in combinations(range(len(edges)), e):
            mask = sum(1 << i for i in subset)
            active = {v for i in subset for v in edges[i]}
            forbidden = sum(p not in target for p in combinations(sorted(active), 2))
            counts = Counter(index[mask ^ bit] for bit in children(mask))
            signature = (e, len(active), e + forbidden, tuple(sorted(counts.items())))
            if signature not in seen:
                seen[signature] = len(classes)
                classes.append(signature)
            index[mask] = seen[signature]
    return k, d, classes, index


def finite(classes, horizon, scale):
    """Enclose every P_U(j) in multiples of 1/scale, including the j=0 recursion."""
    lo = [scale] + [0] * (len(classes) - 1)
    hi = lo.copy()
    for j in range(horizon + 1):
        b = j * (2 * j - 1)
        for i in range(1, len(classes)):
            _, a, z, counts = classes[i]
            denom = b + 2 * j * a + z
            lower, upper = b * lo[i], b * hi[i]
            for p, c in counts:
                lower += c * lo[p]
                upper += c * hi[p]
            lo[i] = lower // denom
            hi[i] = (upper + denom - 1) // denom
    assert all(0 < x <= y <= scale for x, y in zip(lo, hi))
    return lo, hi


def enclose(edges, horizon=100_000, bits=256):
    """Rigorous interval for L_F, with the first child contribution in the lower bound."""
    assert horizon > 0
    k, d, classes, _ = layers(edges)
    scale = 1 << bits
    lo, hi = finite(classes, horizon, scale)
    j = horizon

    def rank(e):
        return (2 * e + d - 1) // d

    correction = []
    for i, (e, _, _, counts) in enumerate(classes[:-1]):
        r = rank(e)
        factor = Fraction(1 if r == rank(max(0, e - 1)) else 2 * j + 2 + k + r, 2 * j + 1)
        weight = prod(2 * j + k + ell for ell in range(1, r + 1))
        child_sum = sum(c * correction[p] for p, c in counts)
        correction.append(Fraction(weight * hi[i], j) + factor * child_sum)
    weight = prod(2 * j + ell for ell in range(1, k + 1))
    counts = classes[-1][-1]
    source = sum(c * lo[p] for p, c in counts)
    lower = weight * (lo[-1] + Fraction(source, 2 * j + k + 1))
    upper = weight * hi[-1] + sum(c * correction[p] for p, c in counts) / 2
    assert 0 < lower < upper
    return lower / (scale << k), upper / (scale << k)


def direct_check(edges):
    """Compute the actual conditional success probabilities by enumerating eligible pairs."""
    k, _, classes, index = layers(edges)
    full = (1 << len(edges)) - 1
    bits = {edge: 1 << i for i, edge in enumerate(edges)}

    @cache
    def walk(mask, outside):
        active = {v for i, edge in enumerate(edges) if mask & (1 << i) for v in edge}
        numerator, denominator = Fraction(0), 0
        for x, y in combinations(sorted(active) + list(outside), 2):
            if y < k:
                bit = bits.get((x, y), 0)
                if bit and not (bit & mask):
                    continue
                if bit:
                    numerator += walk(mask ^ bit, outside)
            elif x >= k:
                numerator += walk(mask, tuple(v for v in outside if v not in (x, y)))
            denominator += 1
        if denominator == 0:
            assert mask == 0 and not outside
            return Fraction(1)
        return numerator / denominator

    scale = 1 << 160
    for j in range(4):
        lo, hi = finite(classes, j, scale)
        for mask in range(full + 1):
            exact = walk(mask, tuple(range(k, k + 2 * j)))
            assert lo[index[mask]] <= scale * exact <= hi[index[mask]]
    walk.cache_clear()


def interval(lo, hi, places=8):
    q = 10**places

    def decimal(t):
        return f"{t // q}.{t % q:0{places}d}"

    return f"[{decimal(int(lo * q))}, {decimal(-((-hi * q) // 1))}]"


def certify(name, lo, hi, left, right):
    """Check the printed strict bracket using exact rational endpoints."""
    assert Fraction(left) < lo <= hi < Fraction(right), name
    print(name, "in", interval(lo, hi), flush=True)


def main():
    bip = tuple((x, y) for x in range(3) for y in range(3, 6))
    prism = clique(3) + clique(3, 3) + ((0, 3), (1, 4), (2, 5))
    for edges in (clique(4), bip, prism):
        direct_check(edges)
    brackets = {
        3: ("74.310319", "74.310321"),
        4: ("61654.2427", "61654.2434"),
        5: ("2761926236", "2761926296"),
    }
    for d in (3, 4, 5):
        k = d + 1
        lo, hi = enclose(clique(k))
        if d == 3:
            cubic = lo, hi
        prefactor = Fraction((2 * factorial(d - 1)) ** k, factorial(k))
        certify(f"C_{d}", prefactor * lo, prefactor * hi, *brackets[d])
    x, y = enclose(clique(4) + clique(4, 4))
    certify("Cubic normalized second factorial moment", x / cubic[1] ** 2, y / cubic[0] ** 2,
            "0.01826307", "0.01826309")
    b, c = enclose(bip)
    p, q = enclose(prism)
    certify("Conditional triangular prism probability", 6*p/(6*p+c), 6*q/(6*q+b),
            "0.87027675", "0.87027677")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
