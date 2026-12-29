"""Exact small-instance checks, reference comparisons, and timing driver."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial
from platform import python_version
from time import perf_counter
import argparse
import resource
import sampler


def perm(lengths):
    p = []
    for k in lengths:
        i = len(p)
        p.extend(range(i+1, i+k))
        p.append(i)
    return tuple(p)


def relabel(g, p):
    return tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in g))


def valid(n, g, lengths):
    assert len(g) == len(set(g)) and all(i < j for i, j in g)
    assert Counter(x for e in g for x in e) == {i: 3 for i in range(n)}
    assert sum(lengths) == n and relabel(g, perm(lengths)) == g


def cubic(n):
    """Independent labelled enumeration by finishing the smallest active vertex."""
    d = [3]*n
    g = []

    def visit(i):
        if i == n:
            yield tuple(g)
            return
        for ends in combinations((j for j in range(i+1, n) if d[j]), d[i]):
            for j in ends:
                d[j] -= 1
                g.append((i, j))
            yield from visit(i+1)
            for j in ends:
                d[j] += 1
                g.pop()

    yield from visit(0)


class Branch(Exception):
    pass


class Replay:
    """Follow a specified path and expose the next random decision."""
    def __init__(self, path):
        self.path = iter(path)

    def step(self, weights):
        if len(weights) == 1:
            return 0
        i = next(self.path, None)
        if i is None:
            raise Branch(weights)
        return i

    def select(self, options):
        ends, values = options
        return values[self.step([x-y for x, y in zip(ends, [0]+ends[:-1])])]

    def index(self, n):
        return self.step([1]*n)


def paths(t, n):
    seen = Counter()

    def visit(path, mass):
        try:
            result = t.sample(n, Replay(path))
        except Branch as decision:
            weights, = decision.args
            total = sum(weights)
            for i, w in enumerate(weights):
                if w:
                    visit(path+(i,), mass*w/total)
        else:
            valid(n, *result)
            seen[result] += mass

    visit((), Fraction(1))
    assert sum(seen.values()) == 1
    return seen


def partitions(n, maximum, parts=()):
    if not n:
        yield tuple(sorted(parts, key=lambda k: (sampler.core(k), k), reverse=True))
    for i in range(1, min(n, maximum)+1):
        yield from partitions(n-i, i, parts+(i,))


def type_mass(t, state, lengths, prob, masses):
    i, rem, _, _ = state
    if not rem:
        masses[lengths] += prob
        return
    k = t.ks[i]
    total = t.count(*state)
    for w, (data, child) in t.children(*state):
        type_mass(t, child, lengths+(k,)*data[0], prob*w/total, masses)


def small(t, n, full):
    labelled = set(cubic(n))
    cls = {}
    for g in labelled:
        if g not in cls:
            for p in permutations(range(n)):
                cls[relabel(g, p)] = g
    assert set(cls) == labelled
    count = t.total(n)
    assert len(set(cls.values())) == count
    masses = Counter()
    type_mass(t, (0, n, 0, 0), (), Fraction(1), masses)
    detailed = paths(t, n) if full or n <= 6 else None
    orbit_law = Counter()
    for lengths in partitions(n, n):
        p = perm(lengths)
        denom = 1
        for k, m in Counter(lengths).items():
            denom *= k**m * factorial(m)
        unit = Fraction(1, denom*count)
        fixed = [g for g in labelled if relabel(g, p) == g]
        assert masses[lengths] == unit*len(fixed)
        for g in fixed:
            orbit_law[cls[g]] += unit
            if detailed is not None:
                assert detailed[g, lengths] == unit
    assert sum(masses.values()) == sum(orbit_law.values()) == 1
    assert set(orbit_law.values()) == {Fraction(1, count)}
    print("order", n, "exact orbit probability", Fraction(1, count))


def connected(totals):
    """Inverse Euler transform with exact division."""
    log_derivative = [0]
    out = [0]
    for n in range(1, len(totals)):
        z = n*totals[n] - sum(log_derivative[i]*totals[n-i] for i in range(1, n))
        log_derivative.append(z)
        a, r = divmod(z-sum(i*out[i] for i in range(1, n) if n % i == 0), n)
        assert not r and a >= 0
        out.append(a)
    return out


def small_checks(full):
    t = sampler.Table(16)
    assert t.total(2) == 0
    for n in range(1, 16, 2):
        assert t.total(n) == 0
    for n in (0, 4, 6, 8):
        small(t, n, full)
    for n in (1, 2, 3, 5):
        try:
            t.sample(n, sampler.Draw(37))
        except ValueError:
            continue
        raise AssertionError(n)


def benchmark(n, reps, seed):
    print("Python", python_version(), "seed", seed, flush=True)
    start = perf_counter()
    t = sampler.Table(n)
    all_sizes = [t.total(i) if i % 2 == 0 else 0 for i in range(n+1)]
    conn = connected(all_sizes)
    built = perf_counter()
    print("setup seconds", built-start, "suffix states", t.count.cache_info().currsize,
          "peak RSS (KiB on Linux)", resource.getrusage(0).ru_maxrss, flush=True)
    # OEIS A005638 and Zhu, Table 11.
    for k, u in [(4, 1), (8, 6), (20, 516344), (40, 8845303172513781271)]:
        if n >= k:
            assert all_sizes[k] == u
    if n >= 82:
        assert conn[82] == 292299809726264631977587041748166775174684328531475113
    print("order all connected")
    for i in range(0, n+1, 2):
        print(i, all_sizes[i], conn[i])
    d = sampler.Draw(seed)
    first = perf_counter()
    for _ in range(reps):
        valid(n, *t.sample(n, d))
    elapsed = perf_counter()-first
    print("samples", reps, "including validity checks, seconds", elapsed,
          "peak RSS (KiB on Linux)", resource.getrusage(0).ru_maxrss)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="expand every sample decision at order eight")
    parser.add_argument("--benchmark", type=int)
    parser.add_argument("--reps", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=20261228)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.benchmark:
        benchmark(args.benchmark, args.reps, args.seed)
    else:
        small_checks(args.full)
