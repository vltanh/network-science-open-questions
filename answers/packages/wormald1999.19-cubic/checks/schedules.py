"""Exact checks on ordered terminal histories and on the cubic median."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, prod

from tail import FULL, PAIRS, bits, direct, endpoints, reserve_four, split_eight


def split(word):
    """Read each internal edge's rank from the suffix of the accepted word."""
    inner, outer = [], []
    for edge in reversed(word):
        if edge[0] >= 4:
            outer.append(edge)
        else:
            assert edge[1] < 4
            inner.append((len(outer), edge))
    return tuple(reversed(inner)), tuple(reversed(outer))


def insert(schedule, exterior):
    out = []
    offset = 0
    for j, edge in schedule:
        stop = max(0, len(exterior) - j)
        assert offset <= stop
        out.extend(exterior[offset:stop])
        out.append(edge)
        offset = stop
    out.extend(exterior[offset:])
    return tuple(out)


@cache
def options(missing, exterior):
    """Enumerate all legal pairs including the crossings that kill a successful run."""
    active = sorted({v for edge in missing for v in edge} | set(exterior))
    internal, external, n = [], [], 0
    for edge in combinations(active, 2):
        a, b = edge
        if b < 4:
            if edge not in missing:
                continue
            internal.append(edge)
        elif a >= 4:
            external.append(edge)
        n += 1
    return internal, external, n


def runs(missing, exterior, word=(), mass=Fraction(1)):
    if not missing and not exterior:
        yield word, mass
        return
    internal, external, denominator = options(missing, exterior)
    step = mass / denominator
    for e in internal:
        yield from runs(missing - {e}, exterior, word + (e,), step)
    for e in external:
        yield from runs(missing, exterior - set(e), word + (e,), step)


def rising(j):
    return prod(2 * j + i for i in range(1, 5))


def test_words():
    """Check every joint atom against the ordered matching and rank laws."""
    stable = {}
    for j in range(3):
        outside = frozenset(range(4, 4 + 2 * j))
        matchings = prod(comb(2 * i, 2) for i in range(1, j + 1))
        seen = {}
        for word, mass in runs(frozenset(PAIRS), outside):
            sigma, exterior = split(word)
            assert insert(sigma, exterior) == word
            assert len(exterior) == j
            assert [r for r, _ in sigma] == sorted((r for r, _ in sigma), reverse=True)
            assert set(e for _, e in sigma) == set(PAIRS)
            seen_paths = seen.setdefault(sigma, set())
            assert exterior not in seen_paths
            seen_paths.add(exterior)
            scaled = rising(j) * matchings * mass
            assert stable.setdefault(sigma, scaled) == scaled
        assert all(len(paths) == matchings for paths in seen.values())
        assert stable.keys() == seen.keys()
        assert sum(stable.values()) == rising(j) * direct(FULL, tuple(sorted(outside)))
    # The convention for ranks beyond the available exterior length preserves ties.
    assert insert(((8, (0, 1)), (8, (2, 3)), (0, (0, 2))), ((4, 5),)) == (
        (0, 1), (2, 3), (4, 5), (0, 2))


def test_competing_cliques():
    """At order eight test the minimum rank when both components are cliques."""
    never = len(PAIRS) + 1

    @cache
    def ranks(u, v):
        if not (u or v):
            return {never: Fraction(1)}
        n = u.bit_count() + v.bit_count() + len(endpoints(u)) * len(endpoints(v))
        weights = {}
        for a, b in ((u, v), (v, u)):
            first = b.bit_count() if a == FULL else never
            for bit in bits(a):
                for r, mass in ranks(a ^ bit, b).items():
                    j = min(first, r)
                    weights[j] = weights.get(j, Fraction(0)) + mass / n
        return weights

    masses = ranks(FULL, FULL)
    assert set(masses) == set(range(len(PAIRS)))
    assert sum(masses.values()) == split_eight(FULL, FULL)
    assert masses[0] == 2 * reserve_four(FULL)
    sizes = {len(PAIRS) + j: mass for j, mass in masses.items()}
    moment = sum(length * mass for length, mass in sizes.items())
    assert moment == sum(mass for t in range(12) for length, mass in sizes.items() if t < length)


def test_median():
    """Invert the certified interval for C_3 and use direct pair recursion for G(j)."""
    lo = Fraction("74.310320052973")
    hi = Fraction("74.310320052978")
    for j, a in [(0, 21531), (2, 46362), (3, 53754)]:
        p = direct(FULL, tuple(range(4, 4 + 2 * j)))
        num = rising(j) * p * Fraction(2, 3)
        if j == 0:
            assert num == 16
        assert Fraction(a, 100000) < num / hi < num / lo < Fraction(a + 1, 100000)
        print(f"Rank at most {j}: {a / 100000:.5f} < F({j}) < {(a + 1) / 100000:.5f}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    test_words()
    test_competing_cliques()
    test_median()
