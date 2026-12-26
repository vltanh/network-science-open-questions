"""Finite cases of the local clique test, with three outside labels."""

from itertools import combinations, permutations, product


def graph(size, edges):
    rows = [0] * size
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return tuple(rows)


def graphs(size):
    pairs = tuple(combinations(range(size), 2))
    for length in range(len(pairs) + 1):
        for edges in combinations(pairs, length):
            yield graph(size, edges)


def common(a, b):
    return (a & b).bit_count()


def principal_rows(m, missing):
    """All pairs of candidate rows giving the same principal square."""
    choices = []
    for i, lost in enumerate(missing):
        full = ((1 << m) - 1) ^ (1 << i)
        reduced = full ^ lost
        choices.append([
            (full | (x << m), reduced | (y << m))
            for x, y in product(range(8), repeat=2)
            if y.bit_count() == x.bit_count() + lost.bit_count()
        ])

    def extend(left, right):
        i = len(left)
        if i == m:
            yield left, right
        else:
            for a, b in choices[i]:
                if all(common(a, c) == common(b, d)
                       for c, d in zip(left, right, strict=True)):
                    yield from extend(left + (a,), right + (b,))

    yield from extend((), ())


def cube(rows, outside):
    """Upper triangle of the principal cube, computed by counting walks."""
    m = len(rows)
    extra = tuple(
        (mask << m) | sum(1 << j for j, row in enumerate(rows) if row & (1 << (m + i)))
        for i, mask in enumerate(outside)
    )
    all_rows = rows + extra
    square = [[common(a, b) for b in all_rows] for a in rows]
    return tuple(
        sum(count for v, count in enumerate(square[i]) if rows[j] & (1 << v))
        for i in range(m) for j in range(i, m)
    )


def exceptions(m):
    """The triangle component versus a triple joined to the outside triangle."""
    if m != 3:
        return set()
    tri = graph(3, combinations(range(3), 2))
    return {
        (tri, tuple(mask << 3 for mask in perm), outside, tri)
        for perm in permutations(tri)
        for outside in graphs(3)
    }


def verify(m):
    possible = tuple(graphs(3))
    count = 0
    collisions = set()
    for missing in graphs(m):
        if not any(missing) or (m == 5 and 0 in missing):
            continue
        for left, right in principal_rows(m, missing):
            count += 1
            a = [cube(left, extra) for extra in possible]
            b = [cube(right, extra) for extra in possible]
            for i, j in product(range(8), repeat=2):
                if a[i] == b[j]:
                    collisions.add((left, right, possible[i], possible[j]))
    assert count == {3: 906, 4: 6756, 5: 30}[m]
    assert collisions == exceptions(m)


def local_status(square, third, omitted, outside_degree=None):
    """Test a candidate using only the indicated principal blocks.

    The input must come from a simple graph. The answer is None when
    clique status for this candidate is ambiguous with the stated data.
    """
    m = len(square)
    if not 0 <= omitted <= 3:
        raise ValueError("The local test allows at most three omissions.")
    if m < 3:
        return False
    gram = [[square[i][j] - (m - 2 + (i == j)) for j in range(m)] for i in range(m)]
    masks = []
    for i, row in enumerate(gram):
        for mask in range(1 << omitted):
            if mask.bit_count() == row[i] and all(
                common(mask, previous) == row[j] for j, previous in enumerate(masks)
            ):
                masks.append(mask)
                break
        else:
            return False
    if any(all(mask & (1 << j) for mask in masks) for j in range(omitted)):
        return False

    row_sums = list(map(sum, gram))

    def agrees(outside):
        for i, x in enumerate(masks):
            for j, y in enumerate(masks):
                base = m * m - 3 * m + 3 - (i == j)
                mixed = row_sums[i] + row_sums[j] - 2 * gram[i][j]
                outer = sum(common(edges, y) for k, edges in enumerate(outside)
                            if x & (1 << k))
                if third[i][j] != base + mixed + outer:
                    return False
        return True

    if not any(agrees(outside) for outside in graphs(omitted)):
        return False
    if m == omitted == 3 and not any(masks):
        return None if outside_degree is None else outside_degree <= 2
    return True


def verify_selector():
    for q in range(3, 7):
        for rows in graphs(q):
            second = [[common(a, b) for b in rows] for a in rows]
            third = [[sum(total for v, total in enumerate(row) if mask & (1 << v))
                      for mask in rows] for row in second]
            for m in range(3, q + 1):
                selection = (1 << m) - 1
                complete = all((row | (1 << i)) & selection == selection
                               for i, row in enumerate(rows[:m]))
                maximal = complete and all(row & selection != selection for row in rows[m:])
                arg = ([row[:m] for row in second[:m]], [row[:m] for row in third[:m]], q - m)
                actual = local_status(*arg)
                if actual is None:
                    assert m == q - m == 3
                    assert all(local_status(*arg, row.bit_count()) == maximal for row in rows[m:])
                else:
                    assert actual == maximal


if __name__ == "__main__":
    verify_selector()
    for size in (3, 4, 5):
        verify(size)
    print("The principal-block classification agrees with all reduced cases.")
