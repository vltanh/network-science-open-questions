"""Exact low-degree support, orthogonal projection and rank calculations."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod

from cores import costs, incidence


def supports(n, q, a, b):
    """Each graph has integer weight a^m b^(N-m)."""
    edges = tuple(combinations(range(n), 2))
    stars = incidence(n, edges)
    N = len(edges)
    total = (a + b)**N
    maps = list(range(2**N))
    weights = [a**mask.bit_count() * b**(N-mask.bit_count()) for mask in maps]
    assert sum(weights) == total
    success = [int(cost == 0) for cost in costs(n, q, edges)]
    low = [comb(n - 1, d) * a**d * b**(n-1-d) for d in range(q)]
    L = sum(low)
    S = sum(d * wt for d, wt in enumerate(low))
    h = [d * L - S if d < q else 0 for d in range(n)]
    assert sum(x * y for x, y in zip(h, low)) == 0
    for marked in ((0,), (0, 0), (0, 1), (0, 0, 1, 1), (0, 0, 1, 2), (0, 1, 2, 3)):
        cover = 0
        for v in marked:
            cover |= stars[v]
        moment = restricted = reduced = 0
        for mask, wt in enumerate(weights):
            term = prod(h[(mask & stars[v]).bit_count()] for v in marked)
            smaller = success[mask & ~cover]
            assert term * success[mask] == term * smaller
            moment += wt * term
            restricted += wt * term * success[mask]
            reduced += wt * smaller
        assert total * restricted == reduced * moment

    # Transform by independent centred edge coordinates, keeping integer numerators.
    transform = success.copy()
    conditional = 0
    for i in range(N):
        bit = 1 << i
        for mask in maps:
            if mask & bit:
                continue
            x, y = transform[mask], transform[mask | bit]
            transform[mask] = b * x + a * y
            transform[mask | bit] = a * b * (y - x)
            conditional += (weights[mask] // b) * (success[mask] - success[mask | bit])**2
    assert transform[0] == sum(w * y for w, y in zip(weights, success))
    squared = [Fraction(x*x, (a*b)**mask.bit_count()) for mask, x in enumerate(transform)]
    assert sum(squared) == total * transform[0]
    weighted = sum(mask.bit_count() * entry for mask, entry in enumerate(squared))
    assert weighted == total * Fraction(a*b, a+b) * conditional

    # Project a triangle together with a disjoint edge by alternating over the triangle.
    triangle = sum(1 << edges.index(e) for e in combinations(range(3), 2))
    free = 1 << edges.index((3, 4))
    terms = [mask for mask in maps if mask & triangle == mask]
    outside = 0
    for mask in maps:
        if mask & triangle:
            continue
        delta = sum((-1)**(3 - s.bit_count()) * success[mask | s] for s in terms)
        outside += (weights[mask] // b**3) * (b if mask & free else -a) * delta
    assert transform[triangle | free] == (a*b)**3 * outside
    print("Support factorization and orthogonal identities passed for", (n, q, a, b))


def pair_support(n, q, a, b):
    """Check simultaneous deletion and mixed moments on overlapping supports."""
    edges = tuple(combinations(range(n), 2))
    stars = incidence(n, edges)
    N = len(edges)
    success = [int(cost == 0) for cost in costs(n, q, edges)]
    low = [comb(n - 1, d) * a**d * b**(n - 1 - d) for d in range(q)]
    H = sum(low)
    K = sum(d * wt for d, wt in enumerate(low))
    ext = [comb(n - 2, d) * a**d * b**(n - 2 - d) for d in range(q)]
    standard = sum(ext[:-1])**2
    boundary = 2 * ext[-1] * sum(ext[:-1])
    blocks = ((0,), (0, 1), (0, 2), (2, 3), (4,))
    cases = ((1,), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (0, 1, 2), (0, 1, 2, 3, 4))
    sums = [[0, 0, 0] for _ in cases]
    masks = [sum(1 << i for i, edge in enumerate(edges) if any(v in edge for v in block))
             for block in blocks]
    covered = [sum(1 << k for k in range(N) if any(masks[i] >> k & 1 for i in case))
               for case in cases]
    for mask, ok in enumerate(success):
        d = [(mask & s).bit_count() for s in stars]
        weights = []
        for block in blocks:
            if len(block) == 1:
                deg = d[block[0]]
                weights.append(deg * H - K if deg < q else 0)
                continue
            i, j = block
            if not mask >> edges.index(block) & 1 or max(d[i], d[j]) > q or min(d[i], d[j]) >= q:
                weights.append(0)
            else:
                weights.append(standard if max(d[i], d[j]) == q else -boundary)
        prob = a**mask.bit_count() * b**(N-mask.bit_count())
        for case, cover, row in zip(cases, covered, sums):
            exterior = success[mask & ~cover]
            term = prod(weights[i] for i in case)
            assert term * ok == term * exterior
            row[0] += prob * term
            row[1] += prob * term * ok
            row[2] += prob * exterior
    assert sums[0][0] == 0
    assert all((a+b)**N * joint == mean * reduced for mean, joint, reduced in sums)
    print("Overlapping pair moments passed for", (n, q, a, b))


def palette_lists(q):
    perms = list(permutations(range(q)))
    for bans in product(range(q + 1), repeat=q):
        possible = any(all(x != y for x, y in zip(p, bans)) for p in perms)
        assert possible == (q in bans or len(set(bans)) > 1)
    print("Extension test passed at palette", q)


def distinct_ranks():
    """Compare inclusion and exclusion of ties with direct sampling of ranks."""
    for N in (6, 9):
        cutoffs = (N // 3, N // 2)
        for groups in (((0,), (1,), (0, 1)), ((0, 1), (0, 1)), ((0,), (1,), (0,), (1,))):
            width = len(groups)

            def value(j, rank, N=N, cutoffs=cutoffs, groups=groups):
                return prod(N * int(rank < cutoffs[k]) - cutoffs[k] for k in groups[j])

            exact = sum(prod(value(j, r) for j, r in enumerate(ranks))
                        for ranks in permutations(range(N), width))
            pairs = list(combinations(range(width), 2))
            alt = 0
            for bits in range(2**len(pairs)):
                blocks = [{j} for j in range(width)]
                for i, (x, y) in enumerate(pairs):
                    if bits >> i & 1:
                        part = blocks[x] | blocks[y]
                        for j in part:
                            blocks[j] = part
                terms = set(map(frozenset, blocks))
                alt += (-1)**bits.bit_count() * prod(
                    sum(prod(value(j, r) for j in part) for r in range(N)) for part in terms
                )
            assert alt == exact
    print("Distinct-rank expansions passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    supports(5, 3, 2, 3)
    supports(6, 3, 3, 2)
    pair_support(6, 3, 3, 2)
    pair_support(5, 4, 2, 3)
    for palette in (3, 4, 5):
        palette_lists(palette)
    distinct_ranks()
