"""Deterministic finite checks for stable role and position reduction."""

from collections import Counter
from itertools import product


def stencil(n, rule):
    return tuple(int(rule(i, j)) for i, j in product(range(n), repeat=2))


def compose(n, a, b):
    return stencil(n, lambda i, j: any(a[n*i+k] and b[n*k+j] for k in range(n)))


def valid(n, table):
    """Check domain, support inclusion and associativity only on realized chains."""
    planes, op = table
    if not all(map(any, planes)):
        return False
    labels = range(len(planes))
    for i, j in product(labels, repeat=2):
        rel = compose(n, planes[i], planes[j])
        z = op[i][j]
        if any(rel) != (z >= 0):
            return False
        if z < 0:
            continue
        if any(a > b for a, b in zip(rel, planes[z])):
            return False
        for k in labels:
            if any(compose(n, rel, planes[k])):
                if op[j][k] < 0 or op[z][k] != op[i][op[j][k]]:
                    return False
    return True


def dist(a, b):
    return sum(x != y for x, y in zip(a, b, strict=True))


def classes(n, accept):
    """Check that the computed pair test really is an equivalence relation."""
    group = tuple(next(j for j in range(n) if accept(i, j)) for i in range(n))
    assert all((group[i] == group[j]) == accept(i, j)
               for i, j in product(range(n), repeat=2))
    return group


def vote(samples):
    c = Counter(samples)
    result, count = c.most_common(1)[0]
    assert count*2 > c.total()
    return result


def blocks(part):
    return [[j for j, u in enumerate(part) if u == v] for v in sorted(set(part))]


def decode(n, table, t):
    planes, op = table
    m = len(planes)
    out = [tuple(x for a in planes for x in a[i*n:i*n+n]) for i in range(n)]
    inc = [tuple(x for a in planes for x in a[i::n]) for i in range(n)]
    actors = classes(n, lambda i, j: max(dist(out[i], out[j]), dist(inc[i], inc[j])) <= t)
    roles = classes(m, lambda i, j: dist(planes[i], planes[j]) <= t)
    if op:
        while True:
            rows = [tuple(roles[y] if y >= 0 else -1 for y in row) for row in op]
            cols = list(zip(*rows))
            new = classes(m, lambda i, j: roles[i] == roles[j] and
                          max(dist(rows[i], rows[j]), dist(cols[i], cols[j])) <= t)
            if new == roles:
                break
            roles = new
    pos, labels = blocks(actors), blocks(roles)
    ties = tuple(vote(planes[r][n*x+y] for r, x, y in product(a, b, c))
                 for a, b, c in product(labels, pos, pos))
    sums = tuple(vote(rows[r][s] for r, s in product(a, b))
                 for a, b in product(labels, repeat=2)) if op else ()
    return actors, roles, ties, sums


def replace(table, k, i, j, value):
    data = [[list(row) for row in array] for array in table]
    data[k][i][j] = value
    return data


def one_error(n, table, outcomes):
    expected = decode(n, table, 0)
    for k, values in enumerate(([0, 1], outcomes)):
        for i, row in enumerate(table[k]):
            for j, v in enumerate(row):
                for z in values:
                    if z != v:
                        assert decode(n, replace(table, k, i, j, z), 1) == expected


def examples(b, c):
    n = 2*b
    diag = stencil(n, lambda i, j: i//b == j//b)
    full = (1,)*(n*n)
    first = stencil(n, lambda i, j: i < b and j < b)
    cut = tuple(1-x for x in first)

    def table(labels, exceptional):
        planes = [dict(A=full, B=diag, C=cut).get(x, first) for x in labels]
        op = [[c if (x, y) == exceptional else 0 for y in labels] for x in labels]
        return planes, op

    def boundary(left, right, size):
        assert valid(n, left) and valid(n, right)
        l = decode(n, left, 0)
        r = decode(n, right, 0)
        for report in (l, r):
            assert min(map(len, blocks(report[0]))) >= b
            assert min(map(len, blocks(report[1]))) >= c
        assert l != r
        changes = [(k, i, j, other[j])
                   for k in range(2)
                   for i, (row, other) in enumerate(zip(left[k], right[k]))
                   for j, x in enumerate(row) if x != other[j]]
        assert len(changes) == size
        mid = left
        for entry in changes[::2]:
            mid = replace(mid, *entry)
        for clean in (left, right):
            assert sum(dist(x, y) for a, d in zip(clean, mid)
                       for x, y in zip(a, d)) <= (size+1)//2

    boundary(table("A"*c+"C"*(c+1), None), table("A"*(c+1)+"C"*c, None), b*b)
    base = "A"*c+"B"*c
    boundary(table(base, None), table(base, ("B", "B")), c*c)
    a = table(base+"J"*(c+1)+"L"*c+"K"*c, ("J", "K"))
    z = table(base+"J"*c+"L"*(c+1)+"K"*c, ("J", "K"))
    boundary(a, z, c)
    if b == 2 and c == 3:
        one_error(n, a, [-1, 0, c, 2*c, 3*c+1, 4*c+1])
    if b == c == 2:
        one_error(n, table(base, ("B", "B")), range(-1, 2*c))


def partial():
    # Matrix units yield undefined products and distinct supports.
    names = [(i, j) for i in range(2) for j in range(2)] * 2
    planes = [stencil(4, lambda x, y: (x//2, y//2) == pair) for pair in names]
    op = [[names.index((a, d)) if b == c else -1 for c, d in names]
          for a, b in names]
    assert valid(4, (planes, op))
    one_error(4, (planes, op), range(-1, len(names)))


def generator():
    plane = stencil(6, lambda i, j: i//3 == j//3)
    one_error(6, ([plane], []), [])
    assert compose(6, plane, plane) == plane
    bad = replace(([plane], []), 0, 0, 3, 1)[0][0]
    assert compose(6, bad, bad) != plane
    # Pullback commutes with composition, including empty products.
    for a, b in product(product([0, 1], repeat=4), repeat=2):
        def pull(k):
            return stencil(6, lambda i, j: k[2*(i//3)+j//3])
        assert pull(compose(2, a, b)) == compose(6, pull(a), pull(b))


def main():
    for b, c in [(1, 1), (2, 2), (2, 3), (3, 2)]:
        examples(b, c)
    partial()
    generator()
    print("Category, decoding, threshold and generator checks passed.")


if __name__ == "__main__":
    main()
