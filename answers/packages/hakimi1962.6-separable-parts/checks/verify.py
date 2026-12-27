"""Cross-check spectra by row completion, block recursion and witness inspection."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import gcd
from random import Random

from blocks import (below_rank, hard_degrees, inspect, maximum, minimum,
                    profile_gap, realize, spectrum)


def lowlink(n, edges):
    """Each DFS child with no return above the parent finishes one block."""
    adj = [[] for _ in range(n)]
    for i, j in edges:
        adj[i].append(j)
        adj[j].append(i)
    first = [0] * n
    clock, blocks, components = 0, 0, 0

    def visit(i, parent):
        nonlocal clock, blocks
        clock += 1
        first[i] = low = clock
        for j in adj[i]:
            if j == parent:
                continue
            if first[j]:
                low = min(low, first[j])
            else:
                back = visit(j, i)
                blocks += back >= first[i]
                low = min(low, back)
        return low

    for i in range(n):
        if not first[i]:
            components += 1
            visit(i, None)
    return components, blocks


def realizations(d):
    """Complete a row at a time, keeping the residual list realizable."""
    n = len(d)
    a = [[0] * n for _ in d]
    rem = list(d)

    def rows(i):
        if i == n - 1:
            assert rem[i] == 0
            yield tuple(map(tuple, a))
            return
        half = sum(rem[i:]) // 2 - rem[i]

        def fill(j, left):
            if j == n:
                if left == 0:
                    yield from rows(i + 1)
                return
            lo = max(0, rem[j] - half, left - sum(rem[j + 1:]))
            for x in range(lo, min(left, rem[j]) + 1):
                a[i][j] = a[j][i] = x
                rem[j] -= x
                yield from fill(j + 1, left - x)
                rem[j] += x

        yield from fill(i + 1, rem[i])

    yield from rows(0)


def enumerate_graphs(d):
    any_counts, connected = set(), set()
    n = len(d)
    for a in realizations(d):
        assert tuple(map(sum, a)) == d
        c, b = lowlink(n, ((i, j) for i in range(n) for j in range(i) if a[i][j]))
        any_counts.add(b)
        if c == 1:
            connected.add(b)
    return sorted(any_counts), sorted(connected)


@cache
def terminal(d):
    """Possible connected counts, peeling a terminal block at a chosen cut."""
    n = len(d)
    if sum(d) % 2 or sum(d) < 2 * max(n - 1, d[-1]):
        return set()
    if n == 2:
        return {1}
    out = set()
    if d[0] == 1:
        for y in set(d[1:]) - {1}:
            e = list(d[1:])
            e.remove(y)
            e.append(y - 1)
            out.update(b + 1 for b in terminal(tuple(sorted(e))))
        return out
    if 2 * d[-1] + 2 * (n - 2) <= sum(d):
        out.add(1)
    for degree in set(d) - {2}:
        rest = list(d)
        rest.remove(degree)
        for k in range(1, n - 1):
            for local in set(combinations(rest, k)):
                if k == 1:
                    cuts = [local[0]]
                else:
                    # Balance the new excess with the other local excesses.
                    s = sum(local) - 2 * k
                    low = max(s % 2, 2 * (max(local) - 2) - s)
                    cuts = range(2 + low, min(degree, 3 + s), 2)
                for consume in cuts:
                    if consume >= degree:
                        continue
                    e = rest.copy()
                    for x in local:
                        e.remove(x)
                    e.append(degree - consume)
                    out.update(b + 1 for b in terminal(tuple(sorted(e))))
    return out


def witness(d, b, connected):
    """Check compressed output by vertex deletion and by DFS."""
    edges = realize(d, b, connected)
    degrees, c, blocks = inspect(len(d), edges)
    assert (c, blocks) == lowlink(len(d), edges)
    assert tuple(degrees) == tuple(d) and blocks == b, (d, b, connected, edges)
    assert not connected or c == 1, (d, b, edges)


def check(d, direct=False, recursive=True):
    a, c = spectrum(d), spectrum(d, True)
    if direct:
        got = enumerate_graphs(d)
        assert (a, c) == got, (d, (a, c), got)
    if recursive:
        t = sorted(terminal(tuple(sorted(d))))
        assert c == t, (d, c, t)
    assert a == list(range(a[0], a[-1] + 1))
    assert all(y - x <= 2 for x, y in zip(c, c[1:]))
    if profile_gap(Counter(d).values()) is None:
        assert not c or c == list(range(c[0], c[-1] + 1)), (d, c)
    for mode, counts in ((False, a), (True, c)):
        assert minimum(d, mode) == (counts[0] if counts else None)
        assert maximum(d, mode) == (counts[-1] if counts else None)
        for b in counts:
            witness(d, b, mode)


def small():
    direct = {2: 10, 3: 10, 4: 8, 5: 6, 6: 5, 7: 3, 8: 2}
    for n, cap in [(2, 15), (3, 15), (4, 13), (5, 10), (6, 8),
                   (7, 7), (8, 6), (9, 6), (10, 5), (11, 5), (12, 4)]:
        for d in combinations_with_replacement(range(1, cap + 1), n):
            if sum(d) % 2 == 0 and sum(d) >= 2 * d[-1]:
                check(d, d[-1] <= direct.get(n, 0))
    print("Row completion, terminal blocks and witness checks passed.", flush=True)


def families():
    assert spectrum([2] * 7 + [5, 7], True) == [2, 4, 6, 7, 8]
    assert spectrum([2] * 7 + [6, 8], True) == [2, 4, 6]
    for j in range(1, 14):
        d = [2] * (2 * j) + [2 * j + 2] * 2
        check(d, recursive=False)
        assert spectrum(d, True) == list(range(1, len(d), 2))
        assert spectrum(d) == list(range(1, len(d)))
    for d in [[], [1], [4, 5], [1, 1, 4], [0, 2, 2]]:
        assert spectrum(d) == spectrum(d, True) == []
    for k in range(2, 7):
        for values in combinations_with_replacement(range(1, 5), k):
            target = sum(values)
            balanced = any(2 * sum(v) == target
                           for r in range(1, k) for v in combinations(values, r))
            n = 2 * k
            precision = 2 ** (n ** 2)
            d = hard_degrees(values, precision)
            assert (max(d) - min(d)) * precision <= min(d)
            assert all(gcd(x, y) == 1 for x, y in combinations(d, 2))
            assert len(set(d)) == n and all(x % 2 for x in d)
            assert spectrum(d, True) == list(range(1, n - 1 + int(balanced)))
            if balanced:
                witness(d, n - 1, True)
    print("Gap families and promised partition instances passed.", flush=True)


def profiles():
    def partitions(n, maximum):
        if n == 0:
            yield []
        for a in range(min(n, maximum), 0, -1):
            for rest in partitions(n - a, a):
                yield [a, *rest]

    for n in range(2, 22):
        for h in partitions(n, n):
            d = profile_gap(h)
            if d is not None:
                assert sorted(Counter(d).values(), reverse=True) == h
                a = spectrum(d, True)
                assert a and len(a) < a[-1] - a[0] + 1, (d, a)
                for b in (a[0], a[-1]):
                    witness(d, b, True)
    print("Connected gaps for prescribed degree frequencies passed.", flush=True)


def large():
    rng = Random(4231)
    for n in range(4, 26):
        for trial in range(9):
            scale = 2 ** (200 + n)
            if trial < 3:
                d = [scale + rng.randrange(scale) for _ in range(n)]
            elif trial < 6:
                d = [rng.randrange(1, 5) for _ in range(n - 2)] + [scale, scale + 1]
            else:
                d = [scale * rng.randrange(1, 6) for _ in range(n)]
            d[-1] += sum(d) % 2
            if sum(d) < 2 * max(d):
                continue
            rng.shuffle(d)
            for connected in (False, True):
                for b in range(1, n - 1):
                    if below_rank(sorted(d), b, connected):
                        witness(d, b, connected)
    print("Binary multiplicities on permuted labels passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    small()
    families()
    profiles()
    large()
