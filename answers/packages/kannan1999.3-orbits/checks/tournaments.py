"""Sample unlabelled tournaments with fair bits and check finite laws."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from random import Random
from secrets import randbits


def proposal(n):
    """Return c, h and the target exponent m + nz."""
    c = (n-1).bit_length()
    k = (n-1)//3
    h = max(1, k-c)
    return c, h, comb(n, 2) + n*(h+c-k)


def odd_cycles(p):
    seen = set()
    for v in range(len(p)):
        if v in seen:
            continue
        x, j = v, 0
        while x not in seen:
            seen.add(x)
            j += 1
            x = p[x]
        if not j % 2:
            return False
    return True


def arcs(p):
    """Each unordered pair orbit has two coherent orientations."""
    seen = set()
    result = []
    for i, j in combinations(range(len(p)), 2):
        if (i, j) in seen:
            continue
        orbit = []
        a, b = i, j
        while (min(a, b), max(a, b)) not in seen:
            seen.add((min(a, b), max(a, b)))
            orbit.append((a, b))
            a, b = p[a], p[b]
        assert (a, b) == (i, j)
        result.append(orbit)
    return result


def orient(n, orbits, mask):
    """Represent the outgoing edges of vertex i by the set row[i]."""
    row = [set() for _ in range(n)]
    for orbit in orbits:
        reverse = mask & 1
        mask >>= 1
        for a, b in orbit:
            if reverse:
                row[b].add(a)
            else:
                row[a].add(b)
    return row


def below(bound, bits):
    while True:
        x = bits((bound-1).bit_length())
        if x < bound:
            return x


def envelope(n, t):
    return (t*(2*n-t-1)+2)//3


def table(n):
    m = comb(n, 2)
    return [factorial(n)//factorial(n-t) << (m-envelope(n, t))
            for t in range(n+1)]


def sample(n, bits=randbits):
    """Return one representative sampled uniformly by isomorphism class."""
    if n < 0:
        raise ValueError("negative order")
    if n <= 1:
        return [set() for _ in range(n)]
    c, h, m = proposal(n)
    weights = table(n) if n < 32 else None
    while True:
        t = 0
        if weights:
            slot = below(sum(weights), bits)
            while slot >= weights[t]:
                slot -= weights[t]
                t += 1
            available = list(range(n))
            values = [available.pop(below(len(available), bits)) for _ in range(t)]
            budget = comb(n, 2) - envelope(n, t)
        else:
            while t <= n and all(bits(1) == 0 for _ in range(h)):
                t += 1
            if t > n:
                continue
            values = [bits(c) for _ in range(t)]
            if any(i >= n for i in values) or len(set(values)) != t:
                continue
            budget = m - (c+h)*t
        p = list(range(n))
        for i, v in zip(sorted(values), values):
            p[i] = v
        if any(p[v] == v for v in values) or not odd_cycles(p):
            continue
        orbits = arcs(p)
        b = len(orbits)
        penalty = budget - b
        assert penalty >= 0
        if bits(penalty) == 0:
            return orient(n, orbits, bits(b))


def classes(n):
    """Generate orbits independently by adjacent label swaps."""
    pairs = list(combinations(range(n), 2))
    def move(mask, k):
        p = list(range(n))
        p[k], p[k+1] = p[k+1], p[k]
        out = 0
        for j, (a, b) in enumerate(pairs):
            x, y = p[a], p[b]
            i = pairs.index((min(x, y), max(x, y)))
            out |= (((mask >> j) & 1) ^ (x > y)) << i
        return out

    idx = {}
    for mask in range(1 << len(pairs)):
        if mask in idx:
            continue
        idx[mask] = mask
        todo = [mask]
        while todo:
            a = todo.pop()
            for k in range(n-1):
                b = move(a, k)
                if b not in idx:
                    idx[b] = mask
                    todo.append(b)
    return idx


def total_variation(p, q):
    return sum(abs(p[i] - q[i]) for i in p)/2


def best_error(sizes, grouped, u):
    """Maximize overlap by filling piecewise linear segments in slope order."""
    pieces = []
    for group in grouped.values():
        den = sum(sizes[i] for i in group)
        y = F(0)
        for x in sorted({u[i]*den/sizes[i] for i in group}):
            slope = sum(F(sizes[i], den) for i in group if x*sizes[i] <= den*u[i])
            pieces.append((slope, x-y))
            y = x
    left = best = F(1)
    for slope, step in sorted(pieces, reverse=True):
        gain = min(step, left)
        best -= slope*gain
        left -= gain
    assert left == 0
    return best


def check_order(n):
    c, h, m = proposal(n)
    idx = classes(n)
    sizes = Counter(idx.values())
    pairs = list(combinations(range(n), 2))
    weights = Counter()
    for p in permutations(range(n)):
        if not odd_cycles(p):
            continue
        t = sum(i != j for i, j in enumerate(p))
        orbits = arcs(p)
        b = len(orbits)
        penalty = m - (c+h)*t - b
        assert penalty >= 0
        chance = F(1, 2**((c+h)*t)) * F(1, 2**penalty) * F(1, 2**b)
        assert chance == F(1, 2**m)
        extra = comb(n, 2) - envelope(n, t) - b
        assert extra >= 0
        assert F(table(n)[t]*factorial(n-t), factorial(n)*2**(extra+b)) == 1
        for mask in range(1 << b):
            row = orient(n, orbits, mask)
            assert all((j in row[i]) == (p[j] in row[p[i]]) for i, j in pairs)
            bits = sum((i in row[j]) << k for k, (i, j) in enumerate(pairs))
            weights[idx[bits]] += 1
    assert set(weights) == set(sizes)
    assert set(weights.values()) == {factorial(n)}

    grouped = defaultdict(list)
    for i in sizes:
        row = orient(n, [[p] for p in pairs], i)
        grouped[tuple(sorted(map(len, row)))].append(i)
    q = {i: F(size, 1 << len(pairs)) for i, size in sizes.items()}
    u = {i: F(1, len(sizes)) for i in sizes}
    mass = {}
    for s, group in grouped.items():
        val = factorial(n) * prod(comb(n-1, x) for x in s)
        for a in Counter(s).values():
            val //= factorial(a)
        den = sum(sizes[i] for i in group)
        for i in group:
            mass[i] = F(val*sizes[i], den)
    ktv = {i: v/sum(mass.values()) for i, v in mass.items()}
    optimum = best_error(sizes, grouped, u)
    assert optimum <= min(total_variation(r, u) for r in (q, ktv))
    if n == 5:
        assert optimum > 0
    print(n, len(sizes), total_variation(ktv, u), total_variation(q, u), optimum)


def check_moments():
    for n in range(2, 6):
        m, N = n-1, n*(n-1)
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            row = orient(n, [[e] for e in edges], mask)
            d = [2*len(r)-m for r in row]
            W = sum(z*z for z in d)
            jumps = [8-4*(d[x]-d[y]) for x in range(n) for y in row[x]]
            assert F(sum(jumps), len(jumps)) == F(8*(N-W), N)
            assert F(sum(z*z for z in jumps), len(jumps)) == 64+F((32*n-128)*W, N)
        for a in product(range(n), repeat=n):
            if sum(a) != N//2:
                continue
            d = [2*x-m for x in a]
            W = sum(z*z for z in d)
            mean = second = F(0)
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    prob = F(4*a[i]*(m-a[j]), N*N)
                    z = 8-4*(d[i]-d[j])
                    mean += prob*z
                    second += prob*z*z
            assert mean == F(8*m, n)-F(8*(N-1)*W, N*N)
            assert second == 64*(1-F(1, n)+F(W, N*N))-F(128*W, N)+F(32*W, n)+F(32*W*W, N*N)


if __name__ == "__main__":
    print("order classes conditional-binomial-TV fair-label-TV optimal-score-TV")
    for n in range(1, 7):
        check_order(n)
    check_moments()
    rnd = Random(1999)
    for n in (*range(35), 100):
        r = sample(n, rnd.getrandbits)
        assert all(i not in r[i] for i in range(n))
        assert all((i in r[j]) != (j in r[i]) for i, j in combinations(range(n), 2))
    print("Exchangeable jumps and seeded samples passed")
