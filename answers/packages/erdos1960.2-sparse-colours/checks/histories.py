"""Exact occupation, deletion and variance tests by merging prefix multisets."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product


def add(x, i):
    return x[:i] + (x[i] + 1,) + x[i + 1 :]


def moments(count, total, squares, inc):
    return total + inc * count, squares + 2 * inc * total + inc**2 * count


def verify(n, q, k, signed, budget, horizon, initial):
    vertices = range(n)
    marks = [(0,) * k]
    if signed:
        assert q == 2
        marks = [(0,) + m for m in product(range(2), repeat=k - 1)]
    tests = [(edge, signs) for edge in combinations(vertices, k) for signs in marks]
    size = len(tests)
    assert len(initial) == size
    assignments = tuple(product(range(q), repeat=n))
    masks = tuple(
        tuple(int(len({(c[v] + s) % q for v, s in zip(e, mark)}) == 1)
              for e, mark in tests)
        for c in assignments
    )

    @cache
    def evaluate(state):
        costs = [sum(a * b for a, b in zip(state, mask)) for mask in masks]
        val = min(costs)
        optima = [i for i, cost in enumerate(costs) if val == cost]
        fatal = tuple(all(masks[i][e] for i in optima) for e in range(size))
        active = {v for e, yes in enumerate(fatal) if yes for v in tests[e][0]}
        assert sum(fatal) * n**k <= size * len(active)**k
        stage = 0 if val < budget else len(active) if val == budget else n
        return stage, val <= budget, fatal, val, optima, active

    def erased(state, v):
        # Initial entries remain in both coupled experiments.
        return tuple(initial[i] if v in e else state[i] for i, (e, _) in enumerate(tests))

    def identification(state, vertex, val):
        nbrs = {
            u for i, (edge, _) in enumerate(tests) if state[i] and vertex in edge
            for u in edge if u != vertex
        }
        reduced = tuple(
            0 if vertex in edge else state[i]
            for i, (edge, _) in enumerate(tests)
        )
        for c, mask in zip(assignments, masks):
            if len({c[u] for u in nbrs}) <= 1:
                assert sum(a * b for a, b in zip(reduced, mask)) > val

    # A row stores the number of paths, the sums and sums of squares of
    # lifetime and active time, summed loss and the analogous common-test sums.
    zero = [0] * (6 + 2 * size)
    current = {initial: [1] + zero[1:]}
    occupancy = Fraction(0)
    loss = Fraction(0)
    prev_occ2 = 0
    residual = Fraction(0)
    for t in range(horizon + 2):
        nxt = {}
        count = life = life2 = activity = activity2 = omitted = test2 = 0
        for state, row in current.items():
            paths = row[0]
            stage, alive, fatal, val, optima, active = evaluate(state)
            if k == 2 and q >= 3:
                for v in active:
                    identification(state, v, val)
            assert all(evaluate(erased(state, v))[0] <= stage for v in vertices)
            increments = sum(stage - evaluate(erased(state, v))[0] for v in vertices)
            delta = row[5] + paths * increments
            nxtrow = [
                paths,
                *moments(paths, row[1], row[2], int(alive)),
                *moments(paths, row[3], row[4], stage * alive),
                delta,
            ]
            for i, yes in enumerate(fatal):
                total, sq = moments(paths, row[6 + 2 * i], row[7 + 2 * i],
                                    int(val == budget and yes))
                nxtrow.extend((total, sq))
                test2 += sq
            count += paths
            life += nxtrow[1]
            life2 += nxtrow[2]
            activity += paths * stage * alive
            activity2 += nxtrow[4]
            omitted += delta * alive
            if t == horizon + 1:
                continue
            for i in range(size):
                child = add(state, i)
                stage1, _, _, val1, opt1, _ = evaluate(child)
                assert val1 == val + int(fatal[i]) and stage1 >= stage
                if val1 == val:
                    assert opt1 == [j for j in optima if not masks[j][i]]
                record = nxt.setdefault(child, zero.copy())
                for j, value in enumerate(nxtrow):
                    record[j] += value
        assert count == size**t
        assert n**2 * test2 <= size * activity2
        if t:
            assert (life2 * count - life**2) * n**2 <= t * size * prev_occ2 * count
            occupancy += Fraction(activity, count * n)
            rho = Fraction(k, n)
            assert loss <= ((1 + rho) ** (t - 1) - 1) * occupancy
        loss += Fraction(omitted, count * n**2)
        prev_occ2 = activity2
        current = nxt
        residual = Fraction(test2, count * size)
    assert occupancy > 0 and residual > 0 and loss > 0
    print("History parameters", (n, q, k, signed, budget, horizon),
          "occupation", occupancy, "squared duration", residual)


def wedge():
    n = 5
    pairs = tuple(combinations(range(n), 2))
    for bits in range(2 ** len(pairs)):
        near = [set() for _ in range(n)]
        for i, (x, y) in enumerate(pairs):
            if bits >> i & 1:
                near[x].add(y)
                near[y].add(x)
        for s in (1, 4):
            left = sum(Fraction(len(r)**2, s + len(r)) for r in near)
            right = sum(Fraction(len(a & b), s + len(a & b)) for a in near for b in near)
            assert left <= 2 * right
    print("Weighted common-neighbour counts passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are checked.")
    verify(4, 3, 2, False, 0, 9, (0,) * 6)
    verify(4, 3, 2, False, 1, 8, (1, 1, 1, 1, 1, 0))
    verify(3, 2, 3, True, 0, 9, (0,) * 4)
    verify(3, 2, 3, True, 1, 9, (1, 0, 0, 0))
    verify(5, 2, 3, False, 0, 5, (1,) * 7 + (0,) * 3)
    wedge()
