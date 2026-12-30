"""Finite reference solver for tiny instances. Run from the package root."""

from itertools import combinations, product
from recover import blocks, decode, dist, replace, valid


def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
        return
    for label in range(max(prefix, default=-1)+2):
        yield from partitions(n, prefix+(label,))


def repairs(table, budget):
    coordinates = [(k, i, j) for k in range(2)
                   for i, row in enumerate(table[k]) for j in range(len(row))]
    for count in range(min(budget, len(coordinates))+1):
        for edits in combinations(coordinates, count):
            choices = [[z for z in (range(2) if k == 0 else range(-1, len(table[0])))
                        if z != table[k][i][j]] for k, i, j in edits]
            for values in product(*choices):
                out = table
                for coord, z in zip(edits, values):
                    out = replace(out, *coord, z)
                yield count, out


def reductions(n, table):
    planes, op = table
    for roles in partitions(len(planes)):
        labels = blocks(roles)
        union = [tuple(max(planes[m][i] for m in r) for i in range(n*n))
                 for r in labels]
        charge = sum(dist(planes[m], union[r]) for m, r in enumerate(roles))
        values = [[{roles[op[x][y]] for x in a for y in b if op[x][y] >= 0}
                   for b in labels] for a in labels]
        if any(len(s) > 1 for row in values for s in row):
            continue
        sums = tuple(tuple(next(iter(s), -1) for s in row) for row in values)
        charge += sum((op[x][y] < 0) != (sums[a][b] < 0)
                      for x, a in enumerate(roles) for y, b in enumerate(roles))
        for actors in partitions(n):
            pos = blocks(actors)
            bits = tuple(tuple(rel[n*a[0]+b[0]] for a in pos for b in pos)
                         for rel in union)
            if any(rel[x*n+y] != bits[k][a*len(pos)+b]
                   for k, rel in enumerate(union)
                   for x, a in enumerate(actors) for y, b in enumerate(actors)):
                continue
            if valid(len(pos), (bits, sums)):
                yield len(pos)+len(labels), (actors, roles, bits, sums), charge


def simplest(n, table, budget):
    """Return each minimizing report with its least cost, or {} if infeasible.

    A table is (planes, op), with one row-major bit vector per relation and
    an output label or -1 for each product. Actors and labels start at zero.
    """
    best, winners = n+len(table[0]), {}
    for edits, candidate in repairs(table, budget):
        if not valid(n, candidate):
            continue
        for size, report, loss in reductions(n, candidate):
            total = edits+loss
            if total > budget or size > best:
                continue
            if size < best:
                best, winners = size, {}
            winners[report] = min(total, winners.get(report, budget+1))
    return winners


def main():
    table = ([(1, 0, 0, 0), (0, 0, 0, 1)], [[0, -1], [-1, 1]])
    assert valid(2, table)
    costs = {k: loss for k, _, loss in reductions(2, table)}
    assert costs == {4: 0, 3: 4}
    assert len(simplest(2, table, 0)) == 1
    assert simplest(2, table, 4) == {
        ((0, 1), (0, 0), (plane,), ((0,),)): 4
        for plane in [(1, 0, 0, 1), (1, 0, 0, 0), (0, 0, 0, 1)]}
    assert not simplest(2, ([(0, 0, 0, 0)], [[-1]]), 0)
    # One corrupted bit in a single repeated role with multiplicity three.
    full = ([(1,)*9]*3, [[0]*3 for _ in range(3)])
    damaged = replace(full, 0, 1, 2, 0)
    assert decode(3, damaged, 1) == decode(3, full, 0)
    assert simplest(3, damaged, 1) == {((0,)*3, (0,)*3, ((1,),), ((0,),)): 1}
    print("Exact search, reduction loss and infeasibility checks passed.")


if __name__ == "__main__":
    main()
