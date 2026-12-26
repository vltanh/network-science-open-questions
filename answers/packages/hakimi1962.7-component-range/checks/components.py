"""Exact component counts and independent finite checks. Python 3.11 or later."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
from random import Random


def balanced(values):
    total = sum(values)
    return bool(values) and total % 2 == 0 and 2 * max(values) <= total


def by_type(histogram):
    """Prescribed positive degrees as a mapping from values to multiplicities.

    Return (maximum, blocks, pairs), where blocks are multiplicity maps and
    pairs maps each degree to its remaining number of equal pairs. Return
    None for infeasible input.
    """
    degrees = sorted(histogram, reverse=True)
    assert all(d > 0 and histogram[d] > 0 for d in degrees)
    required = sum(1 << i for i, d in enumerate(degrees) if histogram[d] % 2)
    pairs = Counter({d: histogram[d] // 2 for d in degrees})

    @cache
    def group(support):
        labels = [d for i, d in enumerate(degrees) if support >> i & 1]
        block = {d: 1 if histogram[d] % 2 else 2 for d in labels}
        mass = sum(d * m for d, m in block.items())
        if mass % 2:
            return None
        gap = 2 * labels[0] - mass
        for d in labels:
            if gap <= 0:
                break
            copies = min((histogram[d] - block[d]) // 2, (gap + 2*d - 1) // (2*d))
            block[d] += 2 * copies
            gap -= 2 * d * copies
        if gap > 0:
            return None
        return 1 - sum(m // 2 for m in block.values()), block

    @cache
    def solve(mask):
        need = mask & required
        if not need:
            return 0, 0
        pivot = need & -need
        best = None
        rest = mask ^ pivot
        sub = rest
        while True:
            support = sub | pivot
            choice = group(support)
            if choice is not None:
                suffix = solve(mask ^ support)
                if suffix is not None:
                    gain = choice[0] + suffix[0]
                    if best is None or gain > best[0]:
                        best = gain, support
            if not sub:
                return best
            sub = (sub - 1) & rest

    start = (1 << len(degrees)) - 1
    answer = solve(start)
    if answer is None:
        return None
    optimum = sum(pairs.values()) + answer[0]
    blocks = []
    mask = start
    while mask & required:
        support = solve(mask)[1]
        block = group(support)[1]
        blocks.append(block)
        for d, m in block.items():
            pairs[d] -= m // 2
        mask ^= support
    assert len(blocks) + sum(pairs.values()) == optimum
    assert all(n >= 0 for n in pairs.values())
    used = Counter({d: 2 * p for d, p in pairs.items()})
    for block in blocks:
        used.update(block)
        mass = sum(d * n for d, n in block.items())
        assert mass % 2 == 0 and 2 * max(block) <= mass
        assert sum(block.values()) <= mass // 2 + 1
    assert used == histogram
    return optimum, blocks, pairs


def parity_bound(histogram):
    singles = [d for d, n in histogram.items() if n % 2]
    e = sum(x % 2 == 0 for x in singles)
    return sum(n // 2 for n in histogram.values()) + min(
        len(singles) // 3, (len(singles) + e) // 4
    )


def pack_singles(entries, exceptional):
    """Construct parity-tight blocks with a nonempty residual of size at least three."""
    odd = [x for x in entries if x % 2]
    even = [x for x in entries if x % 2 == 0]
    r, e = len(entries), len(even)
    k = min(r // 3, (r + e) // 4)
    assert r >= 3 and len(odd) % 2 == 0
    if e >= k:
        blocks = [[even.pop()] for _ in range(k)]
        for block in blocks:
            pool = odd if odd else even
            block.extend([pool.pop(), pool.pop()])
    else:
        blocks = [[even.pop(), odd.pop(), odd.pop()] for _ in range(e)]
        blocks.extend([[odd.pop() for _ in range(4)] for _ in range(k-e)])
    blocks[0].extend(odd + even)
    parity = int(3*e < r)
    for block in blocks:
        if balanced(block):
            continue
        assert len(block) == 3 and all(map(exceptional, block))
        i = next(i for i, x in enumerate(block) if x % 2 == parity)
        donor, j = next(
            (other, j)
            for other in blocks if len(other) > 3 or not any(map(exceptional, other))
            for j, y in enumerate(other) if y % 2 == parity and not exceptional(y)
        )
        block[i], donor[j] = donor[j], block[i]
    assert all(map(balanced, blocks))
    assert sorted(x for block in blocks for x in block) == sorted(entries)
    return blocks


def by_slack(histogram):
    """Exact maximum with parameter max(0, largest degree minus twice smallest)."""
    if not histogram:
        return 0
    delta, largest = min(histogram), max(histogram)
    total = sum(d * n for d, n in histogram.items())
    if total % 2 or 2 * largest > total:
        return None
    gap = largest - 2 * delta
    if gap <= 1:
        return parity_bound(histogram)
    if delta < gap:
        return by_type(histogram)[0]

    def exceptional(x):
        return x < delta + gap or x > 2 * delta

    singles = [d for d, n in histogram.items() if n % 2]
    r = len(singles)
    if r >= 3 and r > 9 * sum(map(exceptional, singles)):
        blocks = pack_singles(singles, exceptional)
        assert len(blocks) + sum(n // 2 for n in histogram.values()) == parity_bound(histogram)
        return parity_bound(histogram)
    budget = [r + 3, r + 3]
    keep = {}
    removed = 0
    for d, n in histogram.items():
        if exceptional(d):
            keep[d] = n
        else:
            take = min(budget[d % 2], n // 2)
            budget[d % 2] -= take
            removed += n // 2 - take
            if n % 2 or take:
                keep[d] = 2 * take + n % 2
    return removed + by_type(keep)[0]


def subset_spectrum(values):
    """Pivot recurrence using only the connected realization criterion."""
    @cache
    def counts(mask):
        if not mask:
            return frozenset({0})
        pivot = mask & -mask
        rest = mask ^ pivot
        sub = rest
        result = set()
        while True:
            block = sub | pivot
            ds = [d for i, d in enumerate(values) if block >> i & 1]
            if balanced(ds) and sum(ds) >= 2 * (len(ds) - 1):
                result.update(1 + t for t in counts(mask ^ block))
            if not sub:
                return result
            sub = (sub - 1) & rest

    return counts((1 << len(values)) - 1)


def graph_spectrum(degrees):
    """Exhaust nonnegative strictly upper triangular edge multiplicities."""
    remaining = list(degrees)
    n = len(remaining)
    possibilities = set()

    def visit(i, j, components):
        if i == n:
            possibilities.add(len(set(components)))
        elif remaining[i] == 0:
            visit(i + 1, i + 2, components)
        elif j < n:
            visit(i, j + 1, components)
            left, right = components[i], components[j]
            merged = tuple(left if label == right else label for label in components)
            for mult in range(1, min(remaining[i], remaining[j]) + 1):
                remaining[i] -= mult
                remaining[j] -= mult
                visit(i, j + 1, merged)
                remaining[i] += mult
                remaining[j] += mult

    visit(0, 1, tuple(range(n)))
    return possibilities


def connected(degrees):
    """Construct a connected realization as a map from vertex pairs to weights."""
    assert balanced(degrees)
    n = len(degrees)
    excess = sum(degrees) // 2 - (n - 1)
    assert excess >= 0
    tree = [max(1, d - excess) for d in degrees]
    slack = 2 * (n - 1) - sum(tree)
    assert slack >= 0
    for i, d in enumerate(degrees):
        take = min(d - tree[i], slack)
        tree[i] += take
        slack -= take
    assert slack == 0
    residual = [d - t for d, t in zip(degrees, tree)]
    edges = Counter()

    def add(i, j, multiplicity):
        assert i != j and multiplicity > 0
        edges[min(i, j), max(i, j)] += multiplicity

    # Delete leaves in the tree degree sequence.
    while sum(tree) > 2:
        i, j = tree.index(1), tree.index(max(tree))
        add(i, j, 1)
        tree[i] -= 1
        tree[j] -= 1
    i, j = [v for v, d in enumerate(tree) if d]
    add(i, j, 1)
    # Match opposite half-intervals in a contiguous list of stubs.
    first, second = [], []
    start = 0
    for i, length in enumerate(residual):
        end = start + length
        if start < min(end, excess):
            first.append((i, min(end, excess) - start))
        if max(start, excess) < end:
            second.append((i, end - max(start, excess)))
        start = end
    while first:
        i, a = first.pop()
        j, b = second.pop()
        add(i, j, min(a, b))
        if a > b:
            first.append((i, a-b))
        if b > a:
            second.append((j, b-a))
    assert not second
    totals = [0] * n
    reached = {0}
    for (i, j), count in edges.items():
        totals[i] += count
        totals[j] += count
    for _ in range(n):
        for i, j in edges:
            if i in reached or j in reached:
                reached.update([i, j])
    assert len(reached) == n and tuple(totals) == tuple(degrees)
    return edges


def verify(degrees, exhaust=False):
    histogram = Counter(degrees)
    solution = by_type(histogram)
    optimum = solution[0] if solution else None
    assert by_slack(histogram) == optimum, degrees
    assert (optimum is not None) == (not degrees or balanced(degrees)), degrees
    minimum = max(int(bool(degrees)), len(degrees) - sum(degrees) // 2)
    expected = set() if optimum is None else set(range(minimum, optimum+1))
    assert subset_spectrum(degrees) == expected, degrees
    if exhaust:
        assert graph_spectrum(degrees) == expected, degrees
    if solution:
        assert optimum <= parity_bound(histogram)
        for block in solution[1]:
            connected(tuple(Counter(block).elements()))
    if 1 in expected:
        connected(degrees)


def check_matching():
    for q in (1, 2, 3):
        for x in combinations(range(1, 6), q):
            for y in combinations(range(1, 6), q):
                feasible = {tuple(sorted(a+b for a, b in zip(x, p))) for p in permutations(y)}
                for z in combinations(range(2, 11), q):
                    if sum(x) + sum(y) != sum(z):
                        continue
                    shift = 100 * max(x + y + z)
                    encoded = (
                        [4 * (shift + a) + 1 for a in x]
                        + [4 * (shift + b) + 3 for b in y]
                        + [4 * (2*shift + c) + 4 for c in z]
                    )
                    assert len(set(encoded)) == 3*q
                    assert 100 * max(encoded) <= 201 * min(encoded)
                    counts = subset_spectrum(encoded)
                    assert 1 in counts
                    assert (q in counts) == (z in feasible), (x, y, z)


def run():
    if not __debug__:
        raise RuntimeError("Run the checks with assertions enabled.")
    for n in range(8):
        for degrees in combinations_with_replacement(range(1, 7), n):
            verify(degrees, n <= 6 and max(degrees, default=0) <= 4)
    rng = Random(1962)
    for _ in range(120):
        verify(tuple(rng.randrange(1, 50) for _ in range(9)))
    for d in (1, 2, 50, 10**90):
        losing = (d, d, d, d, 2*d+2)
        verify(losing, d <= 2)
        assert by_slack(Counter(losing)) == 1 < parity_bound(Counter(losing))
        verify((d, d, d, d, 2*d), d <= 2)
    huge = 10**60
    assert by_slack({7: 2*huge, 10: 2*huge, 5: 2*huge, 12: 1}) == 3*huge
    assert by_type({1: 2*huge, 2*huge: 1})[0] == 1
    # Exercise the swap and inventory branches on instances with many types.
    for delta in range(20, 25):
        safe = list(range(delta+2, 2*delta+1))
        for x in (delta, delta+1):
            for y in (2*delta+1, 2*delta+2):
                hist = Counter(safe + [x, y])
                if sum(hist) % 2:
                    continue
                assert by_slack(hist) == parity_bound(hist)
                if (x+y) % 2:
                    continue
                reduced = {d: 2*huge for d in safe}
                reduced.update({x: 1, y: 1})
                assert by_slack(reduced) == len(safe)*huge
    # Force an unbalanced initial triple for each choice of donor parity.
    safe_evens = list(range(104, 158, 2))
    evens = safe_evens[:-9] + [100, 102] + safe_evens[-9:] + [204]
    assert by_slack(Counter(evens)) == 10
    odds = list(range(105, 161, 2)) + [101, 103, 206]
    assert by_slack(Counter(odds)) == 8
    check_matching()
    print("Component counts, constructions and matching checks passed.")


if __name__ == "__main__":
    run()
