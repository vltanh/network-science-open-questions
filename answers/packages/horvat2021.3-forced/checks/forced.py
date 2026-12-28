#!/usr/bin/env python3
"""Search for a disconnected realization. With no arguments run finite checks."""

from bisect import bisect_right
from collections import Counter, namedtuple
from itertools import combinations, combinations_with_replacement, product
from sys import argv


def graphic(ds):
    """Havel–Hakimi, used to check input and output independently."""
    d = list(ds)
    while d:
        d.sort()
        t = d.pop()
        if t < 0 or t > len(d):
            return False
        for i in range(1, t+1):
            d[-i] -= 1
    return True


def distribute(total, bins):
    """One count for each of high A, high B, low A and low B."""
    if len(bins) == 1:
        z = [0]*4
        z[bins[0]] = total
        yield tuple(z)
        return
    for count in range(total+1):
        for row in distribute(total-count, bins[1:]):
            z = list(row)
            z[bins[0]] = count
            yield tuple(z)


def prescriptions(c, p, q):
    """Fix entries at the two cutoffs and place the intermediate degrees."""
    ambiguous = {}
    for d in c:
        if d < p or d > q:
            kinds = (2, 3) if d < p else (0, 1)
            ambiguous[d] = list(distribute(c[d], kinds))
    ties = {p: (0, 1, 2, 3)} if p == q else {p: (0, 2, 3), q: (0, 1, 3)}
    mid = sorted(d for d in c if p < d < q)
    quotas = [sum(c[d] for d in mid if d % 2 == e) for e in (0, 1)]
    for counts in product(*(distribute(c[d], bins) for d, bins in ties.items())):
        for a, b in product(*(range(t+1) for t in quotas)):
            quota = [a, b]
            choices = dict(ambiguous)
            choices.update((d, [z]) for d, z in zip(ties, counts) if c[d])
            for d in mid:
                k = min(quota[d % 2], c[d])
                quota[d % 2] -= k
                choices[d] = [(k, 0, 0, c[d]-k)]
            if all(sum(min(z[i] for z in rows) for rows in choices.values()) <= h
                   <= sum(max(z[i] for z in rows) for rows in choices.values())
                   for i, h in enumerate((p, q))):
                yield choices


def blocks(choices, offset, limit):
    """Group unsplit degree values by the bits needed for their choices."""
    steps = [(0, [(0, 0)])] if offset else []
    used = 0
    for d in sorted(choices, reverse=not offset):
        options = sorted(set(z[offset:offset+2] for z in choices[d]))
        if options == [(0, 0)]:
            continue
        bits = (len(options)-1).bit_length()
        if used + bits > limit:
            yield steps
            used, steps = 0, []
        steps.append((d, options))
        used += bits
    if steps:
        yield steps


State = namedtuple("State", "start end values prefixes requests")


def states(blocks, needed, parity, low_address=None):
    """Admit reachable incoming states, then discard states with no valid suffix."""
    initial = (0, 0, 0, 0)
    boundary = {initial}
    domains = []
    for block in blocks:
        domain = []
        for start in boundary:
            for values in product(*(rows for _, rows in block)):
                acc = list(start)
                prefixes, requests, used = [], [], []
                for (d, _), row in zip(block, values):
                    used.append((d, *row))
                    for i, amount in enumerate(row):
                        acc[i] += amount
                        acc[2+i] += amount*d
                        if low_address and amount and acc[i] <= needed[i]:
                            k = acc[i]
                            target, slot = low_address[k]
                            requests.append((target, slot, i, k, acc[2+i]))
                    prefixes.append(tuple(acc))
                if all(acc[i] <= needed[i] for i in (0, 1)):
                    domain.append(State(start, tuple(acc), used, prefixes, requests))
        domains.append(domain)
        boundary = {s.end for s in domain}
    boundary = {z for z in boundary if z[:2] == needed and z[2] % 2 == parity}
    for i in reversed(range(len(domains))):
        domains[i] = [s for s in domains[i] if s.end in boundary]
        boundary = {s.start for s in domains[i]}
    return domains


def search(domains, n_high, ranks, low_count):
    """Guess separators and split contiguous path intervals into two sides."""
    def compatible(i, x, j, y):
        if i > j:
            return compatible(j, y, i, x)
        if j == i+1 and j != n_high and x.end != y.start:
            return False
        for target, slot, a, rank, total in x.requests:
            if target == j:
                z = y.prefixes[slot]
                cap = z[2+a]+rank*(low_count[a]-z[a])
                if total > rank*(ranks[a]-1)+cap:
                    return False
        return True

    def divide(active):
        if not active:
            return {}
        if not all(active.values()):
            return None
        u = sorted(active)
        for k in range(len(u)+1):
            if k*k > 8*len(u):
                break
            for sep in combinations(u, k):
                intervals = []
                for i in u:
                    if i not in sep:
                        if not intervals or i == n_high or intervals[-1][-1]+1 != i:
                            intervals.append([])
                        intervals[-1].append(i)
                for mask in product((0, 1), repeat=len(intervals)):
                    if mask and mask[0]:
                        continue
                    sides = [set(), set()]
                    for a, interval in zip(mask, intervals):
                        sides[a].update(interval)
                    if any(3*len(side) > 2*len(u) for side in sides):
                        continue
                    for labels in product(*(active[i] for i in sep)):
                        fixed = dict(zip(sep, labels))
                        if any(not compatible(i, fixed[i], j, fixed[j])
                               for i, j in combinations(sep, 2)):
                            continue
                        answer = dict(fixed)
                        for a in (0, 1):
                            other = sides[1-a]
                            allowed = {}
                            for i in sides[a]:
                                allowed[i] = [x for x in active[i]
                                    if all(r[0] not in other for r in x.requests)
                                    and all(compatible(i, x, j, y) for j, y in fixed.items())]
                            child = divide(allowed)
                            if child is None:
                                break
                            answer.update(child)
                        else:
                            return answer
        return None

    return divide(dict(enumerate(domains)))


def solve(ds):
    """Return two nonempty graphical lists, or None if connectedness is forced."""
    if not graphic(ds):
        raise ValueError("Input must be graphical")
    n = len(ds)
    if n < 2:
        return None
    c = Counter(ds)
    if c[0]:
        rest = list(ds)
        rest.remove(0)
        return [0], rest
    width = n.bit_length()
    for p in range(1, n//2):
        for q in range(p, n-p-1):
            if sum(x > q for x in ds) > p+q or sum(x >= p for x in ds) < p+q:
                continue
            for plan in prescriptions(c, p, q):
                high = list(blocks(plan, 0, width))
                low = list(blocks(plan, 2, width))
                locations = [(d, (len(high)+b, i)) for b, block in enumerate(low)
                             for i, (d, _) in enumerate(block)]
                degrees = [d for d, _ in locations]
                address = [locations[bisect_right(degrees, j)-1][1] for j in range(n+1)]
                amin = max(p+1, p+sum(min(z[2] for z in plan[d]) for d in plan))
                amax = min(n-q-1, p+sum(max(z[2] for z in plan[d]) for d in plan))
                for parity in (0, 1):
                    hd = states(high, (p, q), parity, address)
                    if not all(hd):
                        continue
                    for size in range(amin, amax+1):
                        counts = (size-p, n-size-q)
                        ld = states(low, counts, parity)
                        solution = search(hd+ld, len(high), (p, q), counts)
                        if solution is not None:
                            parts = [[d for x in solution.values()
                                      for d, a, b in x.values for _ in range((a, b)[i])]
                                     for i in (0, 1)]
                            assert Counter(parts[0]+parts[1]) == c
                            assert all(parts) and all(graphic(z) for z in parts)
                            return tuple(parts)
    return None


def check_blocks():
    """The two paths have repeated-degree blocks and tight rank comparisons."""
    for top in (9, 10):
        plan = {5: [(1, 1, 1, 1)]}
        for d in range(1, 5):
            plan[d] = list(distribute(2, (2, 3)))
        for d in (6, 7, 8, top):
            plan[d] = list(distribute(2, (0, 1)))
        high = list(blocks(plan, 0, 5))
        low = list(blocks(plan, 2, 5))
        assert len(high) >= 2 and len(low) >= 2
        address = [next((len(high)+b, i) for b, block in enumerate(low)
                        for i, (d, _) in enumerate(block) if d == k)
                   for k in range(6)]
        hd = states(high, (5, 5), 1, address)
        ld = states(low, (5, 5), 1)
        assert all(hd + ld)
        found = search(hd+ld, len(high), (5, 5), (5, 5))
        assert (found is not None) == (top == 9)


def check():
    check_blocks()
    positive = {i: [d for d in combinations_with_replacement(range(1, i), i)
                    if graphic(d)] for i in range(2, 9)}
    for n, lists in positive.items():
        oracle = {tuple(sorted(a+b)) for i in range(2, n//2+1)
                  for a in positive[i] for b in positive[n-i]}
        for d in lists:
            assert (solve(d) is not None) == (d in oracle), d
    assert solve([0]) is None
    assert solve([1, 1, 0]) is not None
    assert solve([3, 2, 2, 2, 2, 2, 1]) is not None
    assert solve([4, 4, 3, 3, 3, 2, 2, 2, 1]) is not None
    assert solve([6, 6, 6, 5, 5, 5, 5, 4, 4]) is None
    # A partition exists, but both maxima must exceed the global Durfee rank.
    example = [7]*5+[6]*7+[4, 4, 3, 2]
    assert solve(example) is not None
    assert sum(x >= 6 for x in example) >= 6 and sum(x >= 7 for x in example) < 7
    for k in range(1, len(example)-5+1):
        for a in combinations(example[5:], k):
            b = tuple((Counter(example)-Counter(a)).elements())
            assert not (graphic(a) and graphic(b))
    print("Graphical partition search agrees with Havel–Hakimi checks.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks")
    if len(argv) == 1:
        check()
    else:
        print(solve(list(map(int, argv[1:]))))
