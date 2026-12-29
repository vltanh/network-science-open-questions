"""Construct and verify binary obstructions to universal traversal words."""
from itertools import product, combinations
from fractions import Fraction
from random import Random


def solve(equations):
    """Packed binary elimination. Each equation is a mask and a right hand bit."""
    pivots = {}
    for mask, rhs in equations:
        while mask:
            j = mask.bit_length()-1
            if j not in pivots:
                pivots[j] = mask, rhs
                break
            row, bit = pivots[j]
            mask ^= row
            rhs ^= bit
        else:
            if rhs:
                return None
    x = 0
    for j in sorted(pivots):
        row, bit = pivots[j]
        x |= (bit ^ ((row & x).bit_count() % 2)) << j
    return x


def hits(q, vertical, word, root=0):
    """A simultaneous prefix scan for every projected pair."""
    saved = {key: [] for key in combinations(range(q), 2)}
    v, mask, bit = root, 1 << (q*q), 0
    for letter in word:
        assert 0 <= letter < 2*(q-1)+vertical
        if letter == 2*(q-1):
            bit ^= 1
            continue
        u = (v+letter//2+1) % q
        if letter % 2 == 0:
            saved[min(v, u), max(v, u)].append((mask, 1-bit))
        mask ^= 1 << (q*v+u)
        bit ^= letter % 2
        v = u
    return saved


def system(q, saved, key):
    i, j = key
    frozen = (1 << (q*i+j)) | (1 << (q*j+i))
    return [(mask & ~frozen, rhs) for mask, rhs in saved[key]]


def left_ports(q, vertical, x):
    ports = []
    for i in range(q):
        for b in (0, 1):
            row = []
            for k in range(1, q):
                j = (i+k) % q
                shift = (x >> (q*i+j)) & 1
                for color in (0, 1):
                    row.append(2*j + (b ^ color ^ shift))
            if vertical:
                row.append(2*i + (1-b))
            ports.append(row)
    return ports


def avoids(ports, start, word, target):
    v = start
    for letter in word:
        u = ports[v][letter]
        if (min(v, u), max(v, u)) == target:
            return False
        v = u
    return True


def switched(q, vertical, n, key, x):
    """Join a twin graph to a circulant graph and retain the old port slots."""
    left = 2*q
    d = left-2+vertical
    r = n-left
    assert r >= d+1 and r*d % 2 == 0
    ports = left_ports(q, vertical, x)
    for v in range(r):
        row = [left + (v+i) % r for i in range(-(d//2), d//2+1) if i]
        if d % 2:
            row.append(left+(v+r//2) % r)
        ports.append(row)
    a, b = (2*i for i in key)
    for old, other, dest in ((a, b, left), (b, a, left+1),
                             (left, left+1, a), (left+1, left, b)):
        ports[old][ports[old].index(other)] = dest
    for i, row in enumerate(ports):
        assert i not in row and len(set(row)) == len(row) == d
        assert all(i in ports[j] for j in row)
    seen = {0}
    pending = [0]
    while pending:
        for u in ports[pending.pop()]:
            if u not in seen:
                seen.add(u)
                pending.append(u)
    assert len(seen) == n
    return ports


def find(q, vertical, n, word):
    """Return a witness graph and start if the chosen projection certifies failure."""
    saved = hits(q, vertical, word)
    for key in saved:
        if 0 in key:
            continue
        x = solve(system(q, saved, key))
        if x is None:
            continue
        ports = switched(q, vertical, n, key, x)
        start = x >> (q*q)
        v = start
        for letter in word:
            v = ports[v][letter]
            assert v < 2*q
        return ports, start
    return None


def exhaustive():
    q = 3
    key = 1, 2
    for vertical in (0, 1):
        slots = [q*i+j for i in range(q) for j in range(q)
                 if i != j and 0 in (i, j)]
        tables = [left_ports(q, vertical, sum(a << k for a, k in zip(bits, slots)))
                  for bits in product((0, 1), repeat=len(slots))]
        for size in range(6):
            for word in product(range(4+vertical), repeat=size):
                possible = any(avoids(p, s, word, (2, 4))
                               for p in tables for s in (0, 1))
                x = solve(system(q, hits(q, vertical, word), key))
                assert (x is not None) == possible
                if x is not None:
                    assert avoids(left_ports(q, vertical, x), x >> 9, word, (2, 4))
        # Consecutive zero-color reverse hits agree. A complementary return can obstruct.
        assert solve(system(q, hits(q, vertical, [0, 2]), (0, 1))) is not None
        assert solve(system(q, hits(q, vertical, [0, 3, 0]), (0, 1))) is None
        if vertical:
            assert solve(system(q, hits(q, 1, [0, 4, 2]), (0, 1))) is None


def character():
    """Exact endpoint character check with R of size two."""
    for vertical in (0, 1):
        d = 6+vertical
        values = []
        for i, j, k, l in product((-1, 1), repeat=4):
            # Rows alpha=(i,j), beta=(k,l) are independent oriented signs.
            x = d-vertical
            for u, v in product((-1, 1), repeat=2):
                # Solve (d I - d B)y = 2 beta for the signed exit expectation.
                det = x*x-4*u*v
                y = Fraction(2*(x*k+2*u*l), det)
                z = Fraction(2*(2*v*k+x*l), det)
                assert d*y == vertical*y+2*u*z+2*k
                assert d*z == 2*v*y+vertical*z+2*l
                # Condition on a specific exit endpoint.
                values.append(i*y+j*z)
        assert sum(values) == 0 and max(values) == 1 and min(values) == -1


if __name__ == "__main__":
    exhaustive()
    character()
    rng = Random(20261228)
    for q in (10, 18, 26):
        for v, n in ((0, 4*q-1), (1, 4*q), (0, 4*q), (1, 4*q+2)):
            for _ in range(3):
                word = [rng.randrange(2*q-2+v) for _ in range(q**4//32)]
                assert find(q, v, n, word) is not None
    print("Exact affine tests, signed exit equations and graph witnesses passed.")
