"""Exact Burnside sampling of simple cubic graph classes, connectivity unrestricted."""
from argparse import ArgumentParser
from bisect import bisect_right
from functools import cache
from itertools import accumulate
from math import comb, factorial as fac, gcd, lcm
from random import Random, SystemRandom


def core(k):
    """Part of k coprime to six."""
    while k % 2 == 0:
        k //= 2
    while k % 3 == 0:
        k //= 3
    return k


def lower(row, i):
    """Spend one unit at a cycle of residual degree i."""
    row = list(row)
    row[i-1] -= 1
    if i > 1:
        row[i-2] += 1
    return tuple(row)


@cache
def links(k, degree, row):
    """Ways to finish a selected cycle among the equal-length cycles."""
    out = []

    def put(start, left, groups, ways):
        if not left:
            rem = list(row)
            for d, b in groups:
                rem[d-1] -= 1
                if d > b:
                    rem[d-b-1] += 1
            out.append((ways, tuple(rem), tuple(groups), diagonal, distances))
            return
        for index in range(start, 9):
            d, b = index // 3 + 1, index % 3 + 1
            if b > min(d, left, k):
                continue
            available = row[d-1] - sum(i == d for i, _ in groups)
            if available:
                divisor = groups.count((d, b)) + 1
                factor = ways * available // divisor
                put(index, left-b, groups + [(d, b)], factor * comb(k, b))

    for diagonal in range(2 if k % 2 == 0 else 1):
        for distances in range(min((degree-diagonal)//2, (k-1)//2) + 1):
            put(0, degree-diagonal-2*distances, [], comb((k-1)//2, distances))
    return out


@cache
def inside(k, row):
    if not any(row):
        return 1
    i = next(i for i, z in enumerate(row) if z)
    rem = list(row)
    rem[i] -= 1
    return sum(w * inside(k, child)
               for w, child, *_ in links(k, i+1, tuple(rem)))


@cache
def fill(k, s, a, b, c):
    """Assign s named unit tokens. Finish all remaining equal-length orbits."""
    if not s:
        return inside(k, (a, b, c))
    return ((a*fill(k, s-1, a-1, b, c) if a else 0)
            + (b*fill(k, s-1, a+1, b-1, c) if b else 0)
            + (c*fill(k, s-1, a, b+1, c-1) if c else 0))


@cache
def local_weight(k, m, a, b, j, u, v):
    z = m-a-b-v
    fillings = fill(k, j+u, a+v, 0, z)
    placements = fac(m) // (fac(z)*fac(a)*fac(b))
    return fillings * placements * (k//2)**j * (k//3)**(u+v)


def menu(weighted):
    weights, choices = zip(*weighted)
    return list(accumulate(weights)), choices


class Draw:
    """Integer draws. The optional pseudorandom seed is for test runs."""
    def __init__(self, seed=None):
        self.rng = SystemRandom() if seed is None else Random(seed)

    def select(self, options):
        ends, values = options
        return values[bisect_right(ends, self.rng.randrange(ends[-1]))]

    def index(self, n):
        return self.rng.randrange(n)


def take(items, count, draw):
    """Remove a uniform ordered selection from a mutable list."""
    out = []
    for _ in range(count):
        i = draw.index(len(items))
        items[i], items[-1] = items[-1], items[i]
        out.append(items.pop())
    return out


def between(edges, first, second, shift):
    a, k = first
    b, q = second
    for i in range(lcm(k, q)):
        edges.append((a+i % k, b+(i+shift) % q))


def histogram(buckets):
    return tuple(len(buckets[d]) for d in (1, 2, 3))


def finish(edges, k, buckets, draw):
    """Realize the inside recurrence using the actual identities of cycles."""
    while any(buckets[1:]):
        degree = next(i for i in (1, 2, 3) if buckets[i])
        start = buckets[degree].pop()
        row = histogram(buckets)
        opts = menu((w*inside(k, child), (groups, diagonal, distances))
                    for w, child, groups, diagonal, distances in links(k, degree, row)
                    if inside(k, child))
        groups, diagonal, distances = draw.select(opts)
        if diagonal:
            edges.extend((start+i, start+i+k//2) for i in range(k//2))
        for shift in take(list(range(1, (k-1)//2+1)), distances, draw):
            edges.extend((start+i, start+(i+shift) % k) for i in range(k))
        changed = []
        for degree2, b in groups:
            other, = take(buckets[degree2], 1, draw)
            for shift in take(list(range(k)), b, draw):
                between(edges, (start, k), (other, k), shift)
            if degree2 > b:
                changed.append((degree2-b, other))
        for residual, other in changed:
            buckets[residual].append(other)


def realize(edges, waiting, start, k, block, draw):
    m, j, u, v = block
    cycles = list(range(start, start+k*m, k))
    buckets = [[], [], [], cycles]
    for cost in (2, 3):
        incoming = waiting.pop((k, cost), [])
        for src, dest in zip(incoming, take(cycles, len(incoming), draw), strict=True):
            between(edges, src, (dest, k), draw.index(gcd(src[1], k)))
            if cost == 2:
                buckets[1].append(dest)
    for src in take(cycles, v, draw):
        waiting.setdefault((2*k//3, 3), []).append((src, k))
        buckets[1].append(src)
    for i in range(j+u):
        row = histogram(buckets)
        options = menu((n*fill(k, j+u-i-1, *lower(row, d)), d)
                       for d, n in enumerate(row, 1) if n)
        d = draw.select(options)
        src, = take(buckets[d], 1, draw)
        key = (k//2, 2) if i < j else (k//3, 3)
        waiting.setdefault(key, []).append((src, k))
        if d > 1:
            buckets[d-1].append(src)
    finish(edges, k, buckets, draw)


class Table:
    """A suffix table for orders up to n. Use one table for repeated samples."""
    def __init__(self, n):
        if n < 0:
            raise ValueError("negative order")
        self.n = n
        self.ks = sorted(range(1, n+1), key=lambda k: (core(k), k), reverse=True)
        self.digit = {k: (n+1)**(2*i) for i, k in enumerate(self.ks)}
        self.fact = [fac(i) for i in range(n+1)]
        self.count = cache(self._count)
        self.options = cache(lambda *state: menu(self.children(*state)))

    def _count(self, i, t, pending, owed):
        if not t:
            return int(not pending)
        if i == self.n:
            return 0
        if self.ks[i] > t:
            return self.count(i+1, t, pending, owed)
        return sum(w for w, _ in self.children(i, t, pending, owed))

    def children(self, i, t, pending, owed):
        k = self.ks[i]
        base = self.n + 1
        digit = self.digit[k]
        a = pending // digit % base
        b = pending // (digit*base) % base
        pending -= (a+b*base)*digit
        owed -= (a+b)*k
        # Incidences going to k/2, k/3 and 2k/3, respectively.
        step_j = self.digit.get(k//2, 0)
        step_u = base*self.digit.get(k//3, 0)
        step_v = base*self.digit.get(2*k//3, 0)
        # Only a cost-three demand at 2k/3 can have an earlier sender (2k).
        prev = pending // step_v % base if k % 3 == 0 else 0
        sizes = range(a+b, (t-owed)//k+1) if k > 1 else [t]
        for m in sizes:
            rem = t-k*m
            choose = self.fact[t] // (self.fact[rem]*k**m*self.fact[m])
            c = m-a-b
            free = a+3*c
            vmax = min(c, (rem-owed)//(2*k//3)) if k % 3 == 0 else 0
            for v in range(vmax+1):
                factor = choose * comb(prev+v, v)
                left = free-2*v
                held = owed+(2*k//3)*v
                umax = min(left, (rem-held)//(k//3)) if k % 3 == 0 else 0
                for u in range(umax+1):
                    cost = held+(k//3)*u
                    state = pending+step_v*v+step_u*u
                    if k % 2:
                        if (left-u) % 2:
                            continue
                        jmax = 0
                    else:
                        jmax = min(left-u, (rem-cost)//(k//2))
                    for j in range(jmax+1):
                        w = local_weight(k, m, a, b, j, u, v)
                        if not w:
                            continue
                        nxt = (i+1, rem, state+step_j*j, cost+(k//2)*j)
                        sub = self.count(*nxt)
                        if sub:
                            yield w*factor*sub, ((m, j, u, v), nxt)

    def total(self, n):
        if not 0 <= n <= self.n:
            raise ValueError("order outside table")
        total, r = divmod(self.count(0, n, 0, 0), self.fact[n])
        assert r == 0
        return total

    def sample(self, n, draw):
        """Return a representative edge list and its auxiliary permutation cycles."""
        if not self.total(n):
            raise ValueError("no cubic graph at this order")
        state = (0, n, 0, 0)
        edges, cycles, waiting = [], [], {}
        while state[1]:
            i, t, _, _ = state
            k = self.ks[i]
            if k > t:
                state = (i+1, *state[1:])
                continue
            block, state = draw.select(self.options(*state))
            if block[0]:
                realize(edges, waiting, n-t, k, block, draw)
                cycles.extend([k]*block[0])
        assert not waiting
        return tuple(sorted((min(a, b), max(a, b)) for a, b in edges)), tuple(cycles)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--seed", type=int)
    args = parser.parse_args()
    if args.n < 4 or args.n % 2 or args.samples < 0:
        parser.error("use even n >= 4 and nonnegative sample count")
    table = Table(args.n)
    print("classes", table.total(args.n), flush=True)
    draw = Draw(args.seed)
    for _ in range(args.samples):
        graph, _ = table.sample(args.n, draw)
        print(" ".join(f"{i}:{j}" for i, j in graph))
