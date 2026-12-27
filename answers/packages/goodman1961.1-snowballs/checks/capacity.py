"""Test the coverage budget and realize extremal seed sets as interview files."""

from collections import deque
from fractions import Fraction
from itertools import product

from design import cyclic, observed, trace
from sampling import replay


def depths(s, k):
    """Compare the digit expansion with unconstrained integer optimization."""
    m = s+k
    units = [k**d for d in range(s)]
    reach = [sum(units[:d+1]) for d in range(s)]
    best = [0]
    for j in range(1, m+1):
        best.append(max(best[j-u]+r for u, r in zip(units, reach) if u <= j))
        remaining = j
        choices = []
        for d in reversed(range(s)):
            copies, remaining = divmod(remaining, units[d])
            choices.extend([d]*copies)
        assert sum(reach[d] for d in choices) == best[j]
        if best[j] >= m:
            return j, choices
    raise AssertionError("Capacity did not reach the target order.")


def forest(k, m, start, ds):
    """Truncate a breadth-first forest, keeping every prescribed root."""
    roots = list(range(start, start+len(ds)))
    rows = {x: [] for x in roots}
    queue = deque(zip(roots, ds, roots[1:]+roots[:1]))
    while queue:
        x, d, successor = queue.popleft()
        if not d or len(rows) == m:
            rows[x].append(successor)
        else:
            for _ in range(min(k, m-len(rows))):
                y = start+len(rows)
                rows[x].append(y)
                rows[y] = []
                queue.append((y, d-1, successor))
    assert len(rows) == m
    for x, row in rows.items():
        row.extend(sorted(set(rows)-set(row)-{x})[:k-len(row)])
    for v in rows:
        assert trace(rows, frozenset({v}), m) == rows.keys()
    return rows, roots


def construct(s, k, z):
    m = s+k
    c, ds = depths(s, k)
    w = (z*c+k**s-1)//k**s
    roots = []
    rows = {}
    for _ in range(z):
        block, entries = forest(k, m, len(rows), ds)
        rows.update(block)
        roots.extend(zip(ds, entries))
    spare = len(rows)
    rows.update(enumerate(cyclic(m+1, k, spare), spare))
    seeds = frozenset(range(len(rows), len(rows)+w))
    rows.update({x: [] for x in seeds})
    slot = 0
    prefix = {}
    for d, x in sorted(roots, reverse=True):
        assert slot % k**d == 0
        ix = slot // k**s
        y = min(seeds)+ix
        for j in reversed(range(d+1, s)):
            i = (j, slot // k**j)
            if i not in prefix:
                prefix[i] = len(rows)
                rows[y].append(prefix[i])
                rows[prefix[i]] = []
            y = prefix[i]
        rows[y].append(x)
        slot += k**d
    for x in range(min(seeds), len(rows)):
        rows[x].extend(range(spare, spare+k-len(rows[x])))
    assert len(observed(rows, s, m)) == z
    A = trace(rows, seeds, s)
    sample = replay({x: rows[x] for x in A}, seeds, s, k, Fraction(1, 3))
    assert (sample.covered, sample.observed, sample.seeded) == (z, z, 0)
    assert sample.estimate == z
    assert w == (z*c+k**s-1)//k**s
    if z == 1:
        assert w == (2 if k == 1 or s == 1 else 1)


if __name__ == "__main__":
    for s, k, z in product(range(1, 8), range(1, 6), [1, 2, 3, 7, 11]):
        construct(s, k, z)
    print("Capacity and extremal group constructions passed.")
