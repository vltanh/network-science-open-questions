"""Exact conditional moments on fibres of the reverse deletion chain."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
from math import comb, factorial, prod

from cores import costs, incidence, prune


def conditional_law(N, sizes, stops):
    """Rank transitions for the descending active counts."""
    law = {(N, ()): Fraction(1)}
    for step, a in enumerate(sizes, 1):
        nxt = Counter()
        for (h, hits), mass in law.items():
            assert a <= h
            for m in range(a - 1, h):
                ranks = (m + 1,) + hits if step in stops else hits
                nxt[m, ranks] += mass * Fraction(comb(m, a - 1), comb(h, a))
        law = nxt
    result = Counter()
    for (h, hits), mass in law.items():
        result[hits] += mass
    return result


def rising(a, k):
    return prod(range(a, a + k))


def weighted_hits(hits, powers):
    return prod(rising(a + sum(powers[:i]), k)
                for i, (a, k) in enumerate(zip(hits, powers)))


def verify(n, palettes):
    edges = tuple(combinations(range(n), 2))
    N = len(edges)
    stars = incidence(n, edges)
    core = [prune(n, palettes[0], 0, mask, stars)[1] for mask in range(2**N)]
    loss = [costs(n, q, edges) for q in palettes]
    code = [sum(int(c[mask] > 0) for c in loss) for mask in range(2**N)]
    assert code[-1] == len(palettes)

    # Propagate all deletion orders with integer path multiplicities.
    frontier = Counter({(2**N - 1, (), (), ()): 1})
    completed = Counter()
    while frontier:
        nxt = Counter()
        for (mask, path, stops, hits), multiplicity in frontier.items():
            bits = mask
            while bits:
                edge = bits & -bits
                bits ^= edge
                child = mask ^ edge
                transition = code[mask] - code[child]
                assert transition in (0, 1)
                active = bool(core[mask] & edge)
                assert active or (not transition and core[mask] == core[child])
                sizes = path + (core[mask].bit_count(),) if active else path
                ranks = (len(sizes),) + stops if transition else stops
                times = (mask.bit_count(),) + hits if transition else hits
                if not code[child]:
                    completed[sizes, ranks, times] += multiplicity * factorial(child.bit_count())
                else:
                    nxt[child, sizes, ranks, times] += multiplicity
        frontier = nxt

    assert sum(completed.values()) == factorial(N)
    by_chain = {}
    for (sizes, stops, hits), mult in completed.items():
        by_chain.setdefault((sizes, stops), Counter())[hits] += mult

    nontrivial = False
    for (sizes, stops), outcomes in by_chain.items():
        mass = sum(outcomes.values())
        nontrivial |= len(outcomes) > 1
        assert all(x > y for x, y in pairwise(sizes))
        assert len(stops) == len(palettes)
        assert conditional_law(N, sizes, stops) == {
            hits: Fraction(count, mass) for hits, count in outcomes.items()
        }
        for powers in ((1,) * len(stops), (3,) * len(stops), tuple(range(len(stops)))):
            moments = rising(N + 1, sum(powers))
            for r, a in enumerate(sizes, 1):
                remaining = sum(k for k, t in zip(powers, stops) if r <= t)
                moments *= Fraction(a, a + remaining)
            assert moments * mass == sum(
                w * weighted_hits(h, powers) for h, w in outcomes.items()
            )
        for i, steps in enumerate(stops):
            mean = (N + 1) * prod(Fraction(a, a + 1) for a in sizes[:steps])
            assert sum(h[i] * w for h, w in outcomes.items()) == mass * mean
            for j in range(i, len(stops)):
                limit = stops[j]
                cross = (N + 1) * (N + 2)
                cross *= prod(Fraction(a, a + 2) for a in sizes[:limit])
                cross *= prod(Fraction(a, a + 1) for a in sizes[limit:steps])
                actual = sum(h[i] * (h[j] + 1) * w for h, w in outcomes.items())
                assert actual == cross * mass
    assert nontrivial
    print("Joint core-clock identities passed for", (n, palettes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    verify(5, (2, 3, 4))
    verify(6, (3, 4))
