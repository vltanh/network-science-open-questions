"""Exact witnesses for parallel-element extrema and independent checks.

Python 3.11 or later. An edge dictionary stores positive integer weights
at pairs of distinct labels i < j, indexed from zero.
"""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from random import Random


def balanced(d):
    return sum(d) % 2 == 0 and max(d, default=0) * 2 <= sum(d)


def verify(d, g):
    degrees = [0] * len(d)
    for (i, j), w in g.items():
        assert 0 <= i < j < len(d) and isinstance(w, int) and w > 0
        degrees[i] += w
        degrees[j] += w
    assert degrees == list(d)
    p = sum(w for w in g.values() if w >= 2)
    e = sum(g.values()) - len(g)
    assert p == e + sum(w >= 2 for w in g.values())
    return p, e


def overlay(g, layer, scale):
    """Add a scaled realization by matching opposite slots in constant runs."""
    size = sum(layer) // 2
    assert balanced(layer)
    if size == 0:
        return
    i = j = 0
    a = b = layer[0]
    while b <= size:
        j += 1
        b += layer[j]
    b -= size
    t = 0
    while t < size:
        while a <= t:
            i += 1
            a += layer[i]
        while b <= t:
            j += 1
            b += layer[j]
        assert i < j
        step = min(a, b)
        g[i, j] += (step - t) * scale
        t = step


def endpoints(w, eps, start):
    """Return parity, lower shift, upper cap, and upper shift.

    Signed floor division keeps the baseline defined for an infeasible degree.
    """
    parity = w % 2
    alpha = (w - 3 * parity) // 2
    return parity, (start - alpha) // 3, alpha // 3, parity * (1 - eps)


def solve_at(d, c0, options, extras, eps, start, z):
    """Prefix sums of the changes in the parity and interval bounds."""
    triples = eps + 2*z
    doubles = start - 3*z
    states = [{(0, 0, 0, 0): None}]
    par = low = high = 0
    for i, rows in enumerate(options):
        p0, shift, cap, offset = rows[0]
        lo0 = max(0, z - shift)
        hi0 = min(cap, z - offset)
        par += p0
        low += lo0
        high += hi0
        new = {}
        for h, (p, shift, cap, offset) in enumerate(rows):
            lo = max(0, z - shift)
            hi = min(cap, z - offset)
            if lo > hi:
                continue
            for old in states[-1]:
                a, b, c, e = old
                if a + h <= extras:
                    key = a + h, b + p - p0, c + lo - lo0, e + hi - hi0
                    new[key] = old, h
        if not new:
            return None
        states.append(new)
    for state in states[-1]:
        a, b, c, e = state
        if a != extras or (par + b) % 2:
            continue
        need = triples - (par + b) // 2
        if low + c <= need <= high + e:
            break
    else:
        return None
    unit = c0.copy()
    for i in reversed(range(len(d))):
        state, h = states[i+1][state]
        unit[i] += h
    twice, thrice = [], []
    slack = need - low - c
    for v, num in zip(d, unit):
        w = v - num
        p, shift, cap, offset = endpoints(w, eps, start)
        lo = max(0, z - shift)
        hi = min(cap, z - offset)
        take = min(hi - lo, slack)
        slack -= take
        degree = p + 2*(lo + take)
        thrice.append(degree)
        twice.append((w - 3*degree) // 2)
    assert slack == 0
    assert sum(twice) == 2*doubles and sum(thrice) == 2*triples
    g = Counter()
    for layer, scale in ((unit, 1), (twice, 2), (thrice, 3)):
        overlay(g, layer, scale)
    assert verify(d, g)[0] >= sum(d) // 2 - sum(unit) // 2
    return dict(g)


def maximize(d):
    """Maximum parallel count and a witness, or None if infeasible."""
    assert all(v > 0 for v in d)
    if not balanced(d):
        return None
    if not d:
        return 0, {}
    m = sum(d) // 2
    leaves = d.count(1)
    x = max(range(len(d)), key=d.__getitem__)
    if d[x] == 1:
        g = Counter()
        overlay(g, d, 1)
        return 0, dict(g)
    first = max((leaves + 1) // 2, d[x] + leaves - m)
    for cost in range(first, min(first + 3, m) + 1):
        resid = m - cost
        eps = resid % 2
        start = (resid - 3*eps) // 2
        if start < 0:
            continue
        c0 = [int(v == 1) for v in d]
        c0[x] = max(0, d[x] - resid)
        extras = 2*cost - sum(c0)
        assert 0 <= extras <= 7
        assert all(0 <= b <= min(v, cost) for b, v in zip(c0, d))
        options = [
            [endpoints(v - b - h, eps, start)
             for h in range(min(extras, min(v, cost) - b) + 1)]
            for v, b in zip(d, c0)
        ]
        parity = sum(row[0][0] for row in options)
        least = min(row[0][1] for row in options)
        candidates = {0, 1}
        for total in range(parity - extras, parity + extras + 1):
            if not (0 <= total <= len(d)) or total % 2:
                continue
            r = total // 2
            candidates.add((r - eps + 1) // 2)
            for l in range(least - 2, least + 3):
                candidates.add(r - eps - l)
        for z in sorted(candidates):
            if 0 <= 3*z <= start:
                g = solve_at(d, c0, options, extras, eps, start, z)
                if g is not None:
                    assert verify(d, g)[0] == m - cost
                    return m - cost, g
    raise AssertionError("no feasible unit layer within the sharp bound")


def least_excess(d):
    """Erdős–Gallai deficits for the minimum excess."""
    desc = sorted(d, reverse=True)
    out = 0
    for j, v in enumerate(desc, 1):
        if v <= j:
            break
        gap = sum(desc[:j]) - j*(j - 1) - sum(min(t, j) for t in desc[j:])
        den = min(2, j)
        out = max(out, (gap + den - 1) // den)
    return out


def rigid_weights(pairs, residual):
    """Recover weights on a forest of trees and odd unicyclic graphs."""
    adj = {}
    for i, j in pairs:
        adj.setdefault(i, set()).add(j)
        adj.setdefault(j, set()).add(i)
    rem = list(residual)
    ans = {}
    while adj:
        i = min(adj, key=lambda v: len(adj[v]))
        j = min(adj[i])
        if len(adj[i]) == 1:
            weight = rem[i]
        else:
            cycle = [i]
            v = j
            while v != i:
                if len(adj[v]) != 2:
                    return None
                nxt, = adj[v] - {cycle[-1]}
                cycle.append(v)
                v = nxt
            if len(cycle) % 2 == 0:
                return None
            twice = rem[i] + sum((1 if k % 2 else -1) * rem[v]
                                 for k, v in enumerate(cycle) if k)
            if twice % 2:
                return None
            weight = twice // 2
        if not 2 <= weight <= min(rem[i], rem[j]):
            return None
        ans[min(i, j), max(i, j)] = weight
        for u, v in ((i, j), (j, i)):
            rem[u] -= weight
            adj[u].remove(v)
            if not adj[u]:
                del adj[u]
    return None if any(rem) else ans


def minimize(d, limit=None):
    """Small instances. Enumerate singleton sets in place of a matching oracle.

    With a limit, return None if the parallel count must exceed it.
    """
    assert all(v > 0 for v in d)
    if not balanced(d):
        return None
    n = len(d)
    m = sum(d) // 2
    e = least_excess(d)
    order = sorted(range(n), key=d.__getitem__, reverse=True)
    pairs = set(combinations(range(n), 2))
    for k in range(min(n, (m if limit is None else min(limit, m)) - e) + 1):
        p = e + k
        singles = m - p
        candidates = sorted(i for i in order[:2*k] if d[i] >= 2)
        for count in range(min(k, p // 2, n, len(pairs) - singles) + 1):
            for h in combinations(combinations(candidates, 2), count):
                active = {i for pair in h for i in pair}
                if active != set(order[:len(active)]):
                    continue
                incidence = Counter(i for edge in h for i in edge)
                if any(d[i] < 2*incidence[i] or
                       (i not in active and d[i] >= n) for i in range(n)):
                    continue
                rest = sorted(pairs.difference(h))
                for f in combinations(rest, singles):
                    residual = list(d)
                    for i, j in f:
                        residual[i] -= 1
                        residual[j] -= 1
                    if any(residual[i] < 2*incidence[i] or
                           (i not in active and residual[i]) for i in range(n)):
                        continue
                    heavy = rigid_weights(h, residual)
                    if heavy is not None:
                        g = dict.fromkeys(f, 1) | heavy
                        assert verify(d, g)[0] == p
                        return p, g
    if limit is None:
        raise AssertionError("no realization found within the excess bound")
    return None


@cache
def enumerate_counts(d):
    """All (parallel, excess) pairs by filling each upper triangular row."""
    if not d:
        return {(0, 0)}

    def fill(i, need, rest, p, e):
        if i == len(d):
            if not need:
                for a, b in enumerate_counts(tuple(sorted(rest))):
                    yield p + a, e + b
            return
        for w in range(max(0, need - sum(d[i+1:])), min(d[i], need) + 1):
            yield from fill(i + 1, need - w, rest + [d[i] - w],
                            p + (w if w > 1 else 0), e + max(0, w - 1))

    return set(fill(1, d[0], [], 0, 0))


def enumerate_layers(d):
    """Small-input reference. Enumerate edge counts and local layer degrees."""
    m = sum(d) // 2
    for units in range(m + 1):
        for triples in range((m - units) // 3 + 1):
            rest = m - units - 3*triples
            if rest % 2:
                continue
            states = {(0, 0)}
            for value in d:
                choices = [
                    (c, b) for c in range(min(value, units) + 1)
                    for b in range(min((value - c) // 3, triples) + 1)
                    if 0 <= value - c - 3*b <= rest and (value - c - 3*b) % 2 == 0
                ]
                states = {(x + c, y + b) for x, y in states for c, b in choices
                          if x + c <= 2*units and y + b <= 2*triples}
                if not states:
                    break
            if (2*units, 2*triples) in states:
                return m - units
    raise AssertionError("no degree split")


def sharp(d, p):
    """Check the singleton gap and the characterization of gap three."""
    m = sum(d) // 2
    leaves = d.count(1)
    peak = max((v for v in d if v >= 2), default=0)
    first = max((leaves + 1) // 2, peak + leaves - m)
    gap = m - p - first
    assert 0 <= gap <= 3
    assert (gap == 3) == (m % 2 == 1 and all(v % 2 == 0 for v in d)
                          and sum(v > 2 for v in d) <= 1)


def additive(t):
    if not t:
        return True
    z = max(t)
    rest = t - {z}
    return any(a + b == z and additive(rest - {a, b}) for a, b in combinations(rest, 2))


def check_triples(t, padding):
    assert len(t) % 3 == 0 and len(set(t)) == len(t) and sum(t) % 2 == 0
    n = len(t) + padding
    d = tuple(n - 1 + v for v in t + (0,)*padding)
    threshold = sum(t) // 2 + 2*(len(t) // 3)
    assert balanced(d)
    assert (minimize(d, threshold) is not None) == additive(set(t))


def check():
    for n in range(9):
        for d in combinations_with_replacement(range(1, 8), n):
            counts = enumerate_counts(d)
            answer = maximize(d)
            if not counts:
                assert answer is None and not balanced(d)
                continue
            assert answer[0] == max(counts)[0]
            sharp(d, answer[0])
            assert least_excess(d) == min(e for p, e in counts)
            if n <= 6:
                assert minimize(d)[0] == min(counts)[0]
    x = (4, 5, 5, 6)
    y = (5, 6, 9, 9, 9)
    assert max(enumerate_counts(x)) == (10, 6)
    assert max((e, p) for p, e in enumerate_counts(x)) == (7, 9)
    assert min(enumerate_counts(y)) == (13, 10)
    assert min((e, p) for p, e in enumerate_counts(y)) == (9, 14)
    assert minimize(y)[0] == 13
    rng = Random(1962)
    for _ in range(400):
        d = tuple(rng.randint(1, 20) for _ in range(rng.randint(3, 10)))
        if balanced(d):
            p, _ = maximize(d)
            assert p == enumerate_layers(d)
            sharp(d, p)
    for d in ((3,)*56, (36,) + (3,)*12, (2,)*19 + (12,), (1,)*12 + (4, 12, 14)):
        assert maximize(d)[0] == enumerate_layers(d)
    big = 10**120 + 7
    for d, expected in (((big, big), big), ((big, big, 1, 1), big - 1),
                        ((big,)*4, 2*big - 4)):
        assert minimize(d)[0] == expected
        sharp(d, maximize(d)[0])
    for _ in range(50):
        d = [rng.randrange(big) + 1 for _ in range(80)]
        d[-1] += sum(d) % 2
        sharp(d, maximize(d)[0])
    for t in combinations(range(1, 10), 6):
        if sum(t) % 2 == 0 and balanced(t):
            check_triples(t, 0)
    check_triples((1, 2, 3, 4, 5, 9), 2)
    check_triples((1, 2, 3, 4, 5, 11), 2)
    print("Parallel-element extrema and witnesses verified.")


if __name__ == "__main__":
    check()

