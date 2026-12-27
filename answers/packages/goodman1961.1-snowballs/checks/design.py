"""Exact finite checks of snowball estimators from outgoing lists."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from sampling import history_mean, replay as sample_estimate


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def trace(rows, seeds, horizon):
    seen = frontier = seeds
    for _ in range(horizon):
        frontier = frozenset(y for x in frontier for y in rows[x]) - seen
        seen |= frontier
        if not frontier:
            break
    return seen


def observed(rows, s, m):
    """Candidate sets are tested using just the available rows."""
    groups = set()
    for x in rows:
        # A candidate leaving the interview file cannot be fully observed.
        try:
            candidate = trace(rows, frozenset({x}), s)
        except KeyError:
            continue
        if len(candidate) == m and candidate <= rows.keys() and all(
            set(rows[i]) <= candidate and trace(rows, frozenset({i}), s) == candidate
            for i in candidate
        ):
            groups.add(candidate)
    return groups


def coefficient(m, u, z, l):
    """Choose l members, requiring a hit in each of u prescribed groups."""
    return sum((-1)**j * comb(u, j) * comb(m*(u+z-j), l) for j in range(u+1))


def check(rows, s, p):
    k = len(rows[0])
    m = k + s
    people = frozenset(range(len(rows)))
    assert all(len(row) == len(set(row)) == k and i not in row and set(row) <= people
               for i, row in enumerate(rows))
    groups = {frozenset(group) for group in combinations(people, m)
              if all(trace(rows, frozenset({v}), s) == set(group) for v in group)}
    count = len(groups)
    outside = people.difference(*groups)
    assert len(outside) == len(people) - m*count
    q = 1-p
    b = q**m
    a = 1-b
    results = []
    files = defaultdict(list)
    closures = defaultdict(list)
    patterns = defaultdict(list)
    pairs = defaultdict(Counter)
    for seeds in subsets(people):
        prob = p**len(seeds)*q**(len(people)-len(seeds))
        A = trace(rows, seeds, s)
        K = trace(rows, seeds, len(rows))
        file = {i: rows[i] for i in A}
        found = observed(file, s, m)
        assert found == {c for c in groups if c <= A}
        B = seeds.difference(*found)
        assert B == seeds & outside
        wet = {c for c in found if c <= trace(file, B, s)}
        assert wet == {c for c in groups if c <= trace(rows, seeds-c, s)}
        z = len(wet)
        x = sum(bool(c & seeds) for c in found)
        y = sum(bool(c & seeds) for c in wet)
        u = len(found)-x
        h = len(found)-z
        assert (z-u, x-y) == (y, h)
        hat = x/a
        replay = z + h/a
        test = sample_estimate(file, seeds, s, k, p)
        assert (test.seeded, test.observed, test.covered, test.estimate) == (x, len(found), z, replay)
        assert test.residual_variance_estimate == b*h/a**2
        assert test.saved_variance_estimate == b*z/a
        closed = sum(1 if any(set(rows[i]) & c for i in K-c) else 1/a
                     for c in groups if c <= K)
        results.append((prob, hat, replay, z, u, closed))
        files[A].append((prob, hat, replay, z))
        closures[K].append((prob, hat, replay, closed))
        patterns[A, B, len(seeds)-len(B), z, h].append(x)
        pairs[B, z][h, y] += p**(len(seeds)-len(B))*q**(m*count-len(seeds)+len(B))
    for (_, z), probs in pairs.items():
        assert sum(probs.values()) == 1
        for h, y in product(range(count-z+1), range(z+1)):
            assert probs[h, y] == comb(count-z, h)*comb(z, y)*a**(h+y)*b**(count-h-y)
    # In the fixed-size design all compatible seed sets have equal mass.
    for (_, _, l, z, h), xs in patterns.items():
        total = coefficient(m, h, z, l)
        assert len(xs) == total
        assert sum(xs) == total*(h+z)-(z*coefficient(m, h, z-1, l) if z else 0)
        lo = max(0, (l+m-1)//m-h)
        hi = min(z, l-h)
        assert set(xs) == set(range(lo+h, hi+h+1))
    for values in closures.values():
        assert len({e for _, _, _, e in values}) == 1
        assert all(sum(row[0]*(row[i]-row[3]) for row in values) == 0 for i in [1, 2])
    conditional_gain = 0
    conditional_var = 0
    for A, values in files.items():
        mass = sum(t[0] for t in values)
        mean = sum(w*x for w, x, _, _ in values)/mass
        assert mean == sum(w*e for w, _, e, _ in values)/mass
        zbar = sum(w*z for w, _, _, z in values)/mass
        d = sum(c <= A for c in groups)
        assert mean == (d-b*zbar)/a
        assert mean == history_mean({i: rows[i] for i in A}, s, k, p)
        admissible = [(B, trace(rows, B, s)) for B in subsets(A & outside)
                      if (A & outside) <= trace(rows, B, s) <= A]
        reduced = []
        for B, reached in admissible:
            z = sum(c <= reached for c in groups)
            reduced.append((p**len(B)*q**(len(A & outside)-len(B))*a**(d-z), z))
        assert sum(w*z for w, z in reduced) == zbar*sum(w for w, _ in reduced)
        conditional_gain += (b/a)**2 * sum(w*(z-zbar)**2 for w, _, _, z in values)
        conditional_var += mass*(mean-count)**2
    assert sum(w*x for w, x, *_ in results) == count
    assert sum(w*e for w, _, e, *_ in results) == count
    ez = sum(w*z for w, _, _, z, _, _ in results)
    eu = sum(w*u for w, _, _, _, u, _ in results)
    seeded_var = sum(w*(x-count)**2 for w, x, *_ in results)
    replay_var = sum(w*(e-count)**2 for w, _, e, *_ in results)
    assert seeded_var == count*b/a and replay_var == (count-ez)*b/a
    assert seeded_var-replay_var == eu/a and replay_var-conditional_var == conditional_gain
    return seeded_var, replay_var, conditional_gain


def cyclic(n, k, start=0):
    return [tuple(start + (i+j) % n for j in range(1, k+1)) for i in range(n)]


def witness(h, k, terminal_size):
    first = (h+1)*k
    return [tuple(range((i+1)*k, (i+2)*k)) for i in range(h+1) for _ in range(k)] + \
        cyclic(terminal_size, k, first)


def main():
    # All small fixed-list digraphs, including networks without targets.
    for n, k, s in [(3, 1, 2), (4, 1, 1), (4, 2, 1), (4, 2, 2), (5, 1, 2)]:
        choices = [list(combinations(set(range(n))-{i}, k)) for i in range(n)]
        for rows in product(*choices):
            check(rows, s, F(2, 5))
    cycle = cyclic(3, 1) + [(0,), (1,)]
    assert check(cycle, 2, F(1, 2))[:2] == (F(1, 7), F(3, 28))
    assert check(cycle + [(4,)], 2, F(1, 2))[2] > 0
    check(cyclic(4, 2) + [(0, 1)], 2, F(1, 3))
    check(cyclic(3, 2) + cyclic(3, 2, 3) + [(0, 3), (1, 4), (2, 5)], 1, F(1, 2))
    for k, s in product(range(1, 4), repeat=2):
        for h in (s, s+1, s+3):
            files = []
            for delta in (0, 1):
                rows = witness(h, k, s+k+delta)
                A = trace(rows, frozenset({0}), h)
                files.append({i: rows[i] for i in A})
                assert len(observed(dict(enumerate(rows)), s, s+k)) == 1-delta
            assert files[0] == files[1]
    print("Exact sampling, replay, history, closure and fixed-size checks passed.")


if __name__ == "__main__":
    main()
