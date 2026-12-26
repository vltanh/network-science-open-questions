"""Independent checks by direct enumeration of legal rectangles and binary matrices."""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def f(t):
    return (t*t) // 4


def edge(i, j):
    return 1 << i | 1 << j


def allowed(m, n, diagonal):
    return [(1 << n) - 1 - ((1 << i) if diagonal else 0) for i in range(m)]


def submasks(full):
    current = full
    while current:
        yield current
        current = (current - 1) & full
    yield 0


def direct(rows, masks, n):
    """Count switches by listing the rectangles, with no factorization by orientation."""
    result = 0
    for i, j in combinations(range(len(rows)), 2):
        common = masks[i] & masks[j]
        for k, l in combinations(range(n), 2):
            pair = edge(k, l)
            if common & pair != pair:
                continue
            result += (rows[i] & pair, rows[j] & pair) in (
                (1 << k, 1 << l), (1 << l, 1 << k)
            )
    return result


def calculate(rows, masks, n, q):
    m = len(rows)
    score = defect = mixed = 0
    distances = [0] * m
    for i, j in combinations(range(m), 2):
        common = masks[i] & masks[j]
        assert common.bit_count() <= q
        a = (rows[i] & ~rows[j] & common).bit_count()
        b = (rows[j] & ~rows[i] & common).bit_count()
        d = a+b
        score += a*b
        mixed += 0 < d < q
        defect += d*(q-d)
        distances[i] += min(d, q-d)
        distances[j] += min(d, q-d)
    margin = 0
    for k in range(n):
        on = sum(row >> k & 1 for row in rows)
        size = sum(mask >> k & 1 for mask in masks)
        margin += on * (size - on)
    assert 4*q*score + (q-1)*defect <= 4*f(q)*margin
    return score, mixed, min(distances)


def arbitrary_masks():
    m = n = 3
    for cells in product(range(3), repeat=m*n):
        masks, rows = [], []
        for i in range(m):
            row = cells[i*n:(i+1)*n]
            masks.append(sum(1 << j for j, x in enumerate(row) if x))
            rows.append(sum(1 << j for j, x in enumerate(row) if x == 2))
        q = max((x & y).bit_count() for x, y in combinations(masks, 2))
        score, _, _ = calculate(rows, masks, n, q)
        assert score == direct(rows, masks, n)


def second_gap(m, n):
    return min((m//2)*(n//2), (1 + m%2)*f(n), (1 + n%2)*f(m))


def rectangles(m, n):
    masks = allowed(m, n, False)
    top = f(m)*f(n)
    gap = second_gap(m, n)
    below = -1
    best_mixed = -1
    attained = False
    for rows in product(range(1 << n), repeat=m):
        score, mixed, edits = calculate(rows, masks, n, n)
        assert score == direct(rows, masks, n)
        assert m*(n-1)*edits <= 16*(top-score)
        if score == top:
            assert mixed == 0 and edits == 0
            attained = True
        else:
            below = max(below, score)
        if mixed:
            best_mixed = max(best_mixed, score)
    assert attained and below == top-gap
    assert best_mixed == top-(m//2)*(n//2)


def loopless(n):
    masks = allowed(n, n, True)
    row_options = [list(submasks(x)) for x in masks]
    # Tabulate direct counts on each legal rectangle before enumerating graphs.
    tables = []
    q = n-2
    for i, j in combinations(range(n), 2):
        table = {}
        for x in row_options[i]:
            for y in row_options[j]:
                count = direct((x, y), (masks[i], masks[j]), n)
                d = ((x ^ y) & masks[i] & masks[j]).bit_count()
                table[x, y] = (count, int(0 < d < q))
        tables.append((i, j, table))
    optimum = f(n) * f(q)
    seen = set()
    for rows in product(*row_options):
        score = mixed = 0
        for i, j, table in tables:
            c, z = table[rows[i], rows[j]]
            score += c
            mixed += z
        if mixed:
            if n >= 5:
                assert mixed >= q
                assert 4*q*score + q*(q-1)**2 <= 4*n*f(n-1)*f(q)
            assert score < optimum
        assert score <= optimum
        if score == optimum:
            seen.add(rows)
    # Independent family of splits. For odd n the two minority sets may be disjoint.
    expected = set()
    low = [mask for mask in range(1 << n) if mask.bit_count() == n//2]
    for a in low:
        for b in low:
            if a != b and (n % 2 == 0 or a & b):
                continue
            for flip in (0, 1):
                expected.add(tuple(
                    (~b if (a >> i & 1) ^ flip else b) & masks[i] for i in range(n)
                ))
    assert seen == expected


def families():
    for m in range(2, 13):
        for n in range(2, 16):
            masks = allowed(m, n, False)
            rows = [(1 << (n//2))-1] * ((m+1)//2)
            rows += [~rows[0] & masks[0]] * (m//2)
            assert direct(rows, masks, n) == f(m)*f(n)
            rows[0] ^= 1 << (n-1)
            assert direct(rows, masks, n) == f(m)*f(n)-(m//2)*(n//2)
    rng = Random(2005)
    for n in range(4, 22):
        masks = allowed(n, n, True)
        low = (1 << (n//2))-1
        rows = [(~low if i < n//2 else low) & masks[i] for i in range(n)]
        score = direct(rows, masks, n)
        assert score == f(n)*f(n-2)
        move = Fraction(score, comb(n, 2)*comb(n-2, 2))
        assert move == (Fraction(n*n-1, 4*n*(n-2)) if n%2 else
                        Fraction(n*(n-2), 4*(n-1)*(n-3)))
        for _ in range(16):
            rows = [rng.getrandbits(n) & mask for mask in masks]
            value, mixed, _ = calculate(rows, masks, n, n-2)
            assert value <= score
            if n >= 5 and mixed:
                assert mixed >= n-2
                assert 4*(n-2)*value + (n-2)*(n-3)**2 <= 4*n*f(n-1)*f(n-2)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    arbitrary_masks()
    for m, n in ((2, 2), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4)):
        rectangles(m, n)
    loopless(4)
    loopless(5)
    families()
    print("Rectangle, mask, loopless and second-maximum checks passed.")


if __name__ == "__main__":
    main()
