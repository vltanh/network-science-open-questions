"""Check the nontrivial one-colored-position blocks against sticker moves."""
from itertools import product

from blocks import Q, assignments, blocks, frame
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


def compose(a, b):
    return a[:48].translate(b)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    check(2)
    check(3)
    for i, a, b in LETTERS:
        assert compose(translation((i, a, 0)), translation((i, 0, b))) == translation((i, a, b))[:48]
    print("Layer coordinates and color phases agree with sticker permutations.")
