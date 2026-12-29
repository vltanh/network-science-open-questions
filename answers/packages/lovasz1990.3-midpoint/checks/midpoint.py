"""Exact finite checks for lattice transitions, traps and interval profiles."""
from collections import Counter
from fractions import Fraction as F
from itertools import product


def move(x, j, a):
    return x[:j] + (x[j] + a,) + x[j+1:]


def midpoint(states, x, j, sign):
    s = 0
    while move(x, j, 2*sign*(s+1)) in states:
        s += 1
    return move(x, j, s*sign)


def check_lattice(states):
    dim = len(next(iter(states)))
    rows = {x: Counter(midpoint(states, x, j, s)
                       for j in range(dim) for s in (-1, 1)) for x in states}
    assert all(set(row) <= states for row in rows.values())
    active = {x for x in states if rows[x][x] < 2*dim}
    columns = Counter()
    for row in rows.values():
        columns.update(row)
    assert (all(columns[y] == 2*dim for y in states)) == (not active)
    if active:
        for v in active:
            if sum(v) < max(map(sum, active)):
                continue
            assert columns[v] == rows[v][v]
            for h in (0, 2*dim):
                p = Counter({x: 1 for x in states})
                for t in range(4):
                    assert p[v] == (rows[v][v]+h)**t
                    nxt = Counter()
                    for x, row in rows.items():
                        nxt[x] += h*p[x]
                        for y, n in row.items():
                            nxt[y] += n*p[x]
                    p = nxt
    return rows


def small_sets():
    grid = list(product(range(3), repeat=2))
    for mask in range(1, 1 << len(grid)):
        states = {x for i, x in enumerate(grid) if mask >> i & 1}
        if all(move(x, j, 2) not in states or move(x, j, 1) in states
               for x in states for j in (0, 1)):
            check_lattice(states)


def cones():
    for d in (3, 4):
        for length in (1, 2, 3):
            states = {x for x in product(range(2*length+1), repeat=d)
                      if max(x) <= 2*min(x)+1}
            rows = check_lattice(states)
            tip = (0,)*d
            assert rows[tip][tip] == 2*d
            assert all(tip not in rows[x] for x in states if x != tip)
            for x in states - {tip}:
                y = move(x, x.index(max(x)), -1)
                assert y in states and sum(y) < sum(x)


def three_points():
    for start in range(3):
        p = [F(int(j == start)) for j in range(3)]
        a = (p[0]-p[2])/2
        b = (F(1, 3)-p[1])/2
        for t in range(18):
            z, w = a*F(3, 4)**t, b*F(1, 4)**t
            assert p == [F(1, 3)+z+w, F(1, 3)-2*w, F(1, 3)-z+w]
            u, v, w = p
            p = [(3*u+v)/4, (u+2*v+w)/4, (v+3*w)/4]


def steps(q, start, inward):
    # The chain on 0 through q+1 has an interior of order q.
    top = q+1 if inward else q-1
    adjust = 0 if inward else 1
    distribution = Counter({start: 1})
    for t in range(10):
        n = 2**t
        assert sum(distribution.values()) == n
        off = int(inward)
        cost = sum(abs(q*distribution[j] - (n if off <= j < q+off else 0))
                   for j in range(top+1))
        r = n % q
        extra = 2*(r or q) if inward and start in (0, top) else 0
        assert cost == 2*r*(q-r) + extra
        if off <= start < q+off:
            counts = Counter(off+(start-off+q*b)//n for b in range(n))
            assert counts == distribution
        nxt = Counter()
        for x, mass in distribution.items():
            nxt[x-(x+adjust)//2] += mass
            nxt[x+(top-x+adjust)//2] += mass
        distribution = nxt


def intervals():
    for q in range(1, 43):
        columns = Counter((x+q*b)//2 for x in range(q) for b in (0, 1))
        assert all(columns[j] == 2 for j in range(q))
        for start in range(q):
            steps(q, start, False)
        for start in range(q+2):
            steps(q, start, True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for these checks")
    small_sets()
    cones()
    three_points()
    intervals()
    print("Stationarity, cone, adjacent and exact interval checks passed.")
