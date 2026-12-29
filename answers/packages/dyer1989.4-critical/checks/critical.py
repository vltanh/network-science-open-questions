"""Integer certificates and exact small cases for random 3-Partition."""

from fractions import Fraction
from itertools import combinations, product
from functools import cache
from math import exp, log

N = 2048
S = 1 << 32
DIGIT = 10


def ceil_ratio(a, b):
    return (a + b - 1) // b


def endpoints(v):
    """Upper bound per bin for the reflected self-convolution, in units 1/(N S²)."""
    assert len(v) == N and all(0 <= a <= 2 * S for a in v)
    assert N * (2 * S) ** 2 < 1 << (8 * DIGIT)
    packed = int.from_bytes(b"".join(a.to_bytes(DIGIT, "little") for a in v), "little")
    data = (packed ** 2).to_bytes(2 * N * DIGIT, "little")
    z = [0] + [int.from_bytes(data[i:i+DIGIT], "little")
               for i in range(0, N * DIGIT, DIGIT)]
    return [max(z[i], z[i+1]) for i in reversed(range(N))]


def step(z):
    """Upper bound for S times 1 - exp(-300*z/(77*N*S²))."""
    scale = 1 << 72
    a = scale - ceil_ratio(300 * z * scale, 77 * N * S * S * (1 << 32))
    assert 0 <= a <= scale
    for _ in range(32):
        a = a * a // scale
    return ceil_ratio(S * (scale - a), scale)


def certificate():
    q = [S] * N
    assert endpoints(q) == [i * S * S for i in reversed(range(1, N+1))]
    for j in range(1, 129):
        g = [ceil_ratio(2 * z, N * S) for z in endpoints(q)]
        q = [step(z) for z in endpoints(g)]
        if 4 * max(q) <= S:
            print(f"At c = 231/200, round {j} gives at most {max(q)}/{S}.")
            return
    raise AssertionError("Contraction certificate did not close")


def check_instance(rows):
    target = sum(rows[0])
    assert all(sum(row) == target for row in rows)
    v = sum(rows, ())
    n = len(v)
    masks = [[] for _ in v]
    for e in combinations(range(n), 3):
        if sum(v[i] for i in e) == target:
            bits = sum(1 << i for i in e)
            for i in e:
                masks[i].append(bits)
    full = (1 << n) - 1

    @cache
    def count(s):
        if not s:
            return 1
        root = (s & -s).bit_length() - 1
        return sum(count(s ^ t) for t in masks[root] if s & t == t)

    def peel(order):
        s = full
        while s:
            for i in order:
                if s & (1 << i):
                    choices = [t for t in masks[i] if t & s == t]
                    if len(choices) == 1:
                        s ^= choices[0]
                        break
            else:
                break
        return s

    residual = peel(range(n))
    assert residual == peel(range(n-1, -1, -1))
    total = count(full)
    assert total == count(residual)
    assert residual or total == 1

    used = set()
    for i, j in combinations(range(n), 2):
        if i // 3 != j // 3 and v[i] == v[j]:
            assert (1 << i) & residual and (1 << j) & residual
            if i // 3 not in used and j // 3 not in used:
                used.update([i // 3, j // 3])
    assert total >= 2 ** (len(used) // 2)
    if len(rows) == 2:
        assert bool(residual) == bool(used)
    return total, residual.bit_count() // 3


def finite():
    for b in range(8):
        triples = [(i, j, b-i-j) for i in range(b+1) for j in range(b-i+1)]
        pairs = sum(u[0] == v[0] for u, v in product(triples, repeat=2))
        assert Fraction(pairs, len(triples) ** 2) == Fraction(2*(2*b+3), 3*(b+1)*(b+2))
        for rows in product(triples, repeat=2):
            check_instance(rows)
        if b <= 4:
            for rows in product(triples, repeat=3):
                check_instance(rows)

    # Distinct values, an alternative formed by the columns.
    assert check_instance(((8, 1, 6), (3, 5, 7), (4, 9, 2))) == (2, 3)
    # Distinct values and uniqueness, with no forced first move.
    assert check_instance(((1, 5, 16), (2, 6, 14), (3, 7, 12), (4, 8, 10))) == (1, 4)
    assert check_instance(((0, 1, 8), (0, 2, 7))) == (2, 2)


def constants():
    """Floating-point display only. The manuscript defines the constants exactly."""
    a = 29 / 30

    def integral(t):
        return (t * t / 4) * (log(t) - 0.5)

    area = 1 - 3 * (1-a)**2
    info = 2*integral(2*a) - integral(4*a-2) - integral(2-2*a)
    lo, hi = 0.5, 1.0
    for _ in range(46):
        u = (lo + hi) / 2
        if log(1-u) + 2*u > 0:
            lo = u
        else:
            hi = u
    print("Constants (approximate):", 9/4 * exp(-2+3*info/area),
          9/4 * 3**0.75 * u*(1-u))


def volume(k):
    """Compare the cycle Gram determinant to a direct spanning tree count."""
    edges = [(i, k + ((i+j) % k)) for i in range(k) for j in range(3)]

    def tree(indices):
        parts = list(range(2*k))
        for j in indices:
            s, t = (parts[v] for v in edges[j])
            if s == t:
                return False
            parts = [s if u == t else u for u in parts]
        return True

    choices = combinations(range(3*k), 2*k-1)
    first = next(t for t in choices if tree(t))
    count = 1 + sum(map(tree, choices))

    def cycle(i):
        v, w = edges[i]
        todo = [(w, {i: 1})]
        while todo:
            x, values = todo.pop()
            if x == v:
                b = [values.get(j, 0) for j in range(3*k)]
                for u in range(2*k):
                    assert sum(z for z, e in zip(b, edges) if u in e) == 0
                return b
            for j in first:
                if j not in values and x in edges[j]:
                    a, b = edges[j]
                    todo.append((a+b-x, values | {j: 1 if a == x else -1}))
        raise AssertionError("No tree path")

    basis = [cycle(i) for i in range(3*k) if i not in first]
    gram = [[sum(x*y for x, y in zip(a, b)) for a in basis] for b in basis]

    def det(m):
        if not m:
            return 1
        return sum((-1)**j * a * det([b[:j]+b[j+1:] for b in m[1:]])
                   for j, a in enumerate(m[0]) if a)

    assert det(gram) == count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    finite()
    for size in (3, 4, 5):
        volume(size)
    certificate()
    constants()
