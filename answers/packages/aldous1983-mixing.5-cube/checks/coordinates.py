"""Check sticker coordinates, tableau matrices and induced products."""
from itertools import permutations, product
from math import isqrt

import numpy as np

from blocks import Q, assignments, blocks, frame, partitions, young
from events import LETTERS, STICKERS, translation


def check(p):
    points = sorted({v for v, _ in STICKERS if sum(map(abs, v)) == p})
    n = len(points)
    parts = ((n-1,), (1,)) + ((),)*(p-2)
    locations = {r: slots[1][0] for slots, r in assignments(tuple(map(sum, parts))).items()}
    phases = set()
    for axis, side, k in product(range(3), (-1, 1), (1, 2, 3)):
        letter = (axis, k, 0) if side == 1 else (axis, 0, k)
        stickers = translation(letter)
        for row, col, phase, mat in blocks(parts, (axis, side, k)):
            assert mat.shape == (1, 1) and mat[0, 0] == Q
            phases.add(phase)
            source = points[locations[col]]
            dest = points[locations[row]]
            for j, normal in enumerate(frame(source)):
                out = stickers[STICKERS.index((source, normal))]
                assert STICKERS[out] == (dest, frame(dest)[(j+phase) % p])
    assert phases == set(range(p))


def product_check(left, right, expected):
    # Use Python integers for dot products at the squared scale.
    defect = left.astype(object) @ right.astype(object) - Q * expected.astype(object)
    assert np.max(np.abs(defect)) < 1000 * Q


def tableaux_check():
    # In content order (0,-1,1), (0,1,-1), the cycle is s_0 s_1.
    sine = isqrt(3 * Q**2 // 4)
    expected = [[-Q//2, -sine], [sine, -Q//2]]
    assert young((2, 1), (1, 2, 0)).tolist() == expected
    perms = list(permutations(range(4)))
    for shape in partitions(4, 4):
        matrices = {s: young(shape, s) for s in perms}
        for s, t in product(perms, repeat=2):
            st = tuple(s[t[i]] for i in range(4))
            product_check(matrices[s], matrices[t], matrices[st])


def induced_check(p, n):
    parts = ((n-2, 1), (1,)) + ((),)*(p-2)
    for axis, side in product(range(3), (-1, 1)):
        powers = {}
        for k in range(4):
            powers[k] = {col: (row, phase, mat) for row, col, phase, mat
                         in blocks(parts, (axis, side, k))}
        for k in range(4):
            for col, (mid, a, first) in powers[k].items():
                row, b, second = powers[1][mid]
                target, phase, mat = powers[(k+1) % 4][col]
                assert row == target and (a+b) % p == phase
                product_check(second, first, mat)


def compose(a, b):
    return a[:48].translate(b)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    tableaux_check()
    induced_check(2, 12)
    induced_check(3, 8)
    check(2)
    check(3)
    for i, a, b in LETTERS:
        assert compose(translation((i, a, 0)), translation((i, 0, b))) == translation((i, a, b))[:48]
    print("Sticker coordinates, phases and matrix products passed.")
