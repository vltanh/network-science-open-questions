"""Exact small block bounds for the face-turn operator."""
import ctypes
import itertools
import math
from functools import lru_cache
from pathlib import Path
import sys

import numpy as np

S = 30
Q = 1 << S
QS = 19
R = 1 << QS


def partitions(n, bound):
    if not n:
        yield ()
    for first in range(min(n, bound), 0, -1):
        for tail in partitions(n - first, first):
            yield (first, *tail)


def degree(shape):
    hooks = (length - j + sum(k > j for k in shape[i+1:])
             for i, length in enumerate(shape) for j in range(length))
    return math.factorial(sum(shape)) // math.prod(hooks)


def shapes(n, p):
    for a in itertools.product(range(n+1), repeat=p):
        if sum(a) != n or a != max(a[j:] + a[:j] for j in range(p)):
            continue
        orbit = math.factorial(n) // math.prod(math.factorial(v) for v in a)
        for parts in itertools.product(*(list(partitions(v, v)) for v in a)):
            yield orbit * math.prod(map(degree, parts)), parts


def transpose(shape):
    return tuple(sum(k >= col for k in shape) for col in range(1, max(shape, default=0)+1))


def small_blocks(limit):
    corners = list(shapes(8, 3))
    for x, edges in shapes(12, 2):
        for y, c in corners:
            d = x * y
            if d > 4 * limit:
                continue
            # Only equal edge sizes allow a cyclic shift fixing sizes.
            orbit = {(edges, c), (tuple(map(transpose, edges)), tuple(map(transpose, c)))}
            if sum(edges[0]) == 6:
                orbit |= {(u[::-1], v) for u, v in orbit}
                h = 4 // len(orbit)
            else:
                h = 2 // len(orbit)
            if (edges, c) == min(orbit) and d <= limit * h:
                yield d, h, edges, c


def turn(v, axis, k):
    w = list(v)
    a, b = (axis+1) % 3, (axis+2) % 3
    for _ in range(k):
        w[a], w[b] = -w[b], w[a]
    return tuple(w)


def frame(v):
    normals = [tuple(v[j] * int(j == i) for j in range(3)) for i in range(3) if v[i]]
    if math.prod(v) == -1:
        normals[1], normals[2] = normals[2], normals[1]
    return normals


@lru_cache(None)
def move(p, axis, side, k):
    points = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(map(abs, v)) == p]
    perm, twist = [], []
    for v in points:
        r = k if v[axis] == side else 0
        w = turn(v, axis, r)
        b = frame(w)
        a = [turn(x, axis, r) for x in frame(v)]
        j = b.index(a[0])
        assert a == b[j:] + b[:j]
        perm.append(points.index(w))
        twist.append(j)
    assert sum(twist) % p == 0 and len(set(perm)) == len(points)
    return tuple(perm), tuple(twist)


@lru_cache(None)
def tableaux(shape):
    """Rows are sequences of contents in standard tableaux."""
    if not shape:
        return ((),)
    rows = []
    for i, k in enumerate(shape):
        if i+1 < len(shape) and shape[i+1] == k:
            continue
        sub = shape[:i] + ((k-1,) if k > 1 else ()) + shape[i+1:]
        rows.extend(t + (k-1-i,) for t in tableaux(sub))
    assert len(rows) == degree(shape) == len(set(rows))
    return tuple(rows)


@lru_cache(None)
def adjacent(shape, i):
    rows = tableaux(shape)
    index = {row: j for j, row in enumerate(rows)}
    diagonal, other, swap = [], [], []
    for j, t in enumerate(rows):
        d = t[i+1] - t[i]
        assert d and (abs(d) == 1) == (t[:i] + (t[i+1], t[i]) + t[i+2:] not in index)
        swap.append(index.get(t[:i] + (t[i+1], t[i]) + t[i+2:], j))
        diagonal.append(Q // d)
        other.append(math.isqrt(Q * Q * (d*d-1) // (d*d)))
    return (np.array(diagonal, np.int64)[:, None], np.array(other, np.int64)[:, None], np.array(swap))


def rounded(a):
    return (a + Q//2) >> S


@lru_cache(12)
def young(shape, perm):
    n = degree(shape)
    a = np.eye(n, dtype=np.int64) * Q
    swaps = []
    v = list(perm)
    while v != sorted(v):
        i = next(j for j in range(len(v)-1) if v[j] > v[j+1])
        v[i], v[i+1] = v[i+1], v[i]
        swaps.append(i)
    for i in reversed(swaps):
        d, u, ix = adjacent(shape, i)
        a = rounded(d * a + u * a[ix])
    return a


def colors(counts, slots):
    if len(counts) == 1:
        yield (slots,)
    else:
        for first in itertools.combinations(slots, counts[0]):
            rem = tuple(j for j in slots if j not in first)
            for tail in colors(counts[1:], rem):
                yield first, *tail


@lru_cache(48)
def assignments(counts):
    return {a: j for j, a in enumerate(colors(counts, tuple(range(sum(counts)))))}


def blocks(parts, letter):
    perm, twist = move(len(parts), *letter)
    indexes = assignments(tuple(map(sum, parts)))
    rank = math.prod(map(degree, parts))
    for slots, col in indexes.items():
        out = tuple(tuple(perm[j] for j in s) for s in slots)
        dest = tuple(tuple(sorted(s)) for s in out)
        row = indexes[dest]
        phase = sum(i * sum(twist[j] for j in s) for i, s in enumerate(slots))
        mat = None
        for part, targets, order in zip(parts, out, dest):
            if len(order) <= 1:
                continue
            matrix = young(part, tuple(order.index(j) for j in targets))
            mat = matrix if mat is None else rounded(np.kron(mat, matrix))
        if mat is None:
            mat = np.array([[Q]], dtype=np.int64)
        yield row * rank, col * rank, phase % len(parts), mat


def face_sum(d, e, c):
    # Basis order: edge assignment, corner assignment, both tableau indices.
    v = math.prod(map(degree, e))
    w = math.prod(map(degree, c))
    dc = len(assignments(tuple(map(sum, c)))) * w
    assert d == v * dc * len(assignments(tuple(map(sum, e))))
    a = np.zeros((d, d), dtype=np.int64)
    b = np.zeros_like(a)
    sine = math.isqrt(3 * Q * Q // 4)
    for letter in itertools.product(range(3), (-1, 1), (1, 2, 3)):
        corners = list(blocks(c, letter))
        for i, j, sign, u in blocks(e, letter):
            for k, l, power, z in corners:
                row = i * dc + k * v
                col = j * dc + l * v
                ix = np.s_[row:row+v*w, col:col+v*w]
                if v == 1:
                    assert abs(u[0,0]) == Q
                    K = z if u[0,0] == Q else -z
                elif w == 1:
                    assert abs(z[0,0]) == Q
                    K = u if z[0,0] == Q else -u
                else:
                    K = rounded(np.kron(u, z))
                if sign:
                    K = -K
                if power:
                    a[ix] += (-K) // 2
                    b[ix] += rounded(K * (sine if power == 1 else -sine))
                else:
                    a[ix] += K
    return np.ascontiguousarray(a + a.T), np.ascontiguousarray(b - b.T)



def check(gram, d, e, c):
    a, b = face_sum(d, e, c)
    if d == 1 and a[0,0] == 36 * Q and b[0,0] == 0:
        assert (e, c) == (((1,)*12, ()), ((1,)*8, (), ()))
        return None
    complex_entries = int(np.any(b))
    mat = (a + 1j*b) if complex_entries else a
    chol = np.linalg.cholesky((31/32)*np.eye(d) - mat / (36*Q))
    x = np.ascontiguousarray(np.rint(chol.real * R), dtype=np.int32)
    y = np.ascontiguousarray(np.rint(chol.imag * R), dtype=np.int32)
    inputs = [u.ctypes.data_as(ctypes.c_void_p) for u in (a,b,x,y)]
    err = gram.residual(d, *inputs, complex_entries)
    assert 0 <= err < 36 * R**2 // 96, (d,e,c,err)
    return err


def main(lib):
    if not __debug__:
        raise SystemExit("Enable assertions")
    gram = ctypes.CDLL(str(Path(lib).resolve()))
    gram.residual.argtypes = [ctypes.c_int] + [ctypes.c_void_p]*4 + [ctypes.c_int]
    gram.residual.restype = ctypes.c_int64
    stationary = maximum = 0
    for d, h, edges, corners in sorted(small_blocks(2357)):
        assert d <= 2400
        defect = check(gram, d, edges, corners)
        if defect is None:
            assert h == 1
            stationary += 1
        else:
            maximum = max(maximum, defect)
    assert stationary == 1
    print("Nonconstant face blocks bounded above. Max scaled row defect", maximum)


if __name__ == "__main__":
    main(sys.argv[1])
