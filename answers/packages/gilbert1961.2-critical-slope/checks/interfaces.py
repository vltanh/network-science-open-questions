"""Finite checks of the interface decisions, substitution and shortcut slope."""
from collections import defaultdict
from decimal import Decimal, localcontext
from functools import cache
from random import Random


STEPS = ((1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1))


def site(n, x, y):
    return (x % n) * n + y % n


@cache
def neighbours(n, u):
    x, y = divmod(u, n)
    return [(site(n, x + i, y + j), i) for i, j in STEPS]


def nonzero_cycle(mask, steps):
    """Find inconsistent potentials on oriented edges of the induced graph."""
    val = {}
    while mask:
        root = (mask & -mask).bit_length() - 1
        val[root] = 0
        todo = [root]
        while todo:
            u = todo.pop()
            mask &= ~(1 << u)
            for v, d in steps(u):
                z = val[u] + d
                if v in val:
                    if z != val[v]:
                        return True
                elif (mask >> v) & 1:
                    val[v] = z
                    todo.append(v)
    return False


@cache
def winds(n, mask):
    return nonzero_cycle(mask, lambda u: neighbours(n, u))


def faces(n):
    triangles = []
    using = defaultdict(list)
    for x in range(n):
        for y in range(n):
            a = site(n, x, y)
            c = site(n, x + 1, y + 1)
            for b in [site(n, x + 1, y), site(n, x, y + 1)]:
                face = (1 << a) | (1 << b) | (1 << c)
                triangles.append(face)
                for u in (a, b, c):
                    using[face ^ (1 << u)].append(face)
    adjacent = defaultdict(list)
    for edge, (u, v) in using.items():
        adjacent[u].append((edge, v))
        adjacent[v].append((edge, u))
    return triangles, adjacent


def trace(mask, seeds, adjacent):
    todo = list(seeds)
    visited = set(seeds)
    known = 0
    while todo:
        face = todo.pop()
        known |= face
        for edge, other in adjacent[face]:
            if other not in visited and (mask & edge) not in (0, edge):
                visited.add(other)
                todo.append(other)
    return known


def exhaustive(n):
    triangles, adjacent = faces(n)
    full = (1 << (n*n)) - 1
    # Torus symmetry translates any common cut to zero.
    cut = sum(1 << i for i in range(n*n) if 0 in divmod(i, n))
    seeds = [f for f in triangles if f & cut]
    unseen = False
    mass = total = 0
    queries, drops = [0] * (n*n), [0] * (n*n)
    for mask in range(full + 1):
        known = trace(mask, seeds, adjacent)
        unseen |= known != full
        lo, hi = known & mask, mask | (full ^ known)
        assert winds(n, lo) == winds(n, mask) == winds(n, hi)
        assert known == trace(lo, seeds, adjacent) == trace(hi, seeds, adjacent)
        if n != 4:
            continue
        # Independent Bernoulli(1/3) vertex colours. Use integer weights.
        wt = 2 ** (n*n - mask.bit_count())
        flag = winds(n, mask)
        total += wt
        mass += flag * wt
        for i in range(n*n):
            if (known >> i) & 1:
                queries[i] += wt
            if flag and not winds(n, mask & ~(1 << i)):
                drops[i] += 2 * wt
    if n == 4:
        assert unseen and total == 3 ** (n*n)
        assert 3 * mass * (total - mass) <= sum(a*b for a, b in zip(queries, drops))


def larger_cuts():
    rng = Random(541)
    n = 9
    triangles, adjacent = faces(n)
    full = (1 << (n*n)) - 1
    for _ in range(1400):
        p = rng.random()
        j = rng.randrange(n)
        cut = sum(1 << i for i in range(n*n) if j in divmod(i, n))
        seeds = [f for f in triangles if f & cut]
        mask = sum(1 << i for i in range(n*n) if rng.random() < p)
        known = trace(mask, seeds, adjacent)
        assert winds(n, mask & known) == winds(n, mask | (full ^ known))


def circuits():
    rng = Random(1961)
    n = 12
    coords = range(-n//2, n//2)
    force = annulus = 0
    edges = defaultdict(list)
    for x in coords:
        for y in coords:
            u = site(n, x, y)
            r = max(abs(x), abs(y))
            if r <= 1:
                force |= 1 << u
            if 3 <= r <= 4:
                annulus |= 1 << u
                for i, j in STEPS:
                    # Signed crossings of a ray from (0, 1/2) to the right.
                    d = j if x > 0 and {y, y+j} == {0, 1} else 0
                    edges[u].append((site(n, x+i, y+j), d))
    cases = set()
    for _ in range(4000):
        p = rng.uniform(.15, .88)
        mask = sum(1 << i for i in range(n*n) if rng.random() < p)
        if rng.randrange(4) == 0:
            mask |= annulus
        if rng.randrange(2):
            mask &= ~force
        H = nonzero_cycle(mask & annulus, edges.get)
        F, G = winds(n, mask), winds(n, mask | force)
        assert not (H and G and not F)
        cases.add((H, F, G))
    assert {(True, True, True), (True, False, False), (False, False, True)} <= cases


def shortcuts():
    # A block has size 2 with probability t and 1 otherwise.
    with localcontext() as ctx:
        ctx.prec = 62
        sigma = Decimal(2) / 3
        root = Decimal(1) / 2
        predicted = 2 / (sigma * (1 + 3*root))
        for h in (Decimal("1e-5"), Decimal("1e-10"), Decimal("1e-16")):
            t = root + h
            lo, hi = Decimal(0), Decimal(1)
            for _ in range(162):
                x = (lo + hi) / 2
                y = (-sigma*x).exp()
                if 1 - (1-t)*y - t*y*y > x:
                    lo = x
                else:
                    hi = x
            assert abs(lo/h - predicted) < 5*h


if __name__ == "__main__":
    exhaustive(3)
    exhaustive(4)
    larger_cuts()
    circuits()
    shortcuts()
    print("Interface decisions, drop inequality, circuit substitution and slope checks passed.")
