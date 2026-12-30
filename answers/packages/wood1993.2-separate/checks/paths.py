"""Exact finite checks of positive-term separation. LP coordinates use thirds."""

from itertools import pairwise, permutations, product


def paths(arcs, start, end, trail):
    """Enumerate by first unused arc, enforcing vertex simplicity for paths."""
    def extend(v, seen, taken):
        if v == end:
            yield taken
            return
        for e in arcs:
            if e[0] == v and e not in taken and (trail or e[1] not in seen):
                yield from extend(e[1], seen | {e[1]}, taken | {e})

    yield from extend(start, {start}, set())


def families(arcs, start, t, trail):
    # Every eligible family has size three and saturates the terminal cut.
    by_exit = {e: [] for e in arcs if e[1] == t}
    assert len(by_exit) == 3
    for p in paths(arcs, start, t, trail):
        last, = p.intersection(by_exit)
        by_exit[last].append(p)
    for p, q, r in product(*by_exit.values()):
        if p.isdisjoint(q) and p.isdisjoint(r) and q.isdisjoint(r):
            yield p | q | r


def full_rank(rows, width):
    # A nonzero minor modulo five certifies a nonzero integer minor.
    for j in range(width):
        k = next(k for k in range(j, len(rows)) if rows[k][j] % 5)
        rows[j], rows[k] = rows[k], rows[j]
        for k in range(j + 1, len(rows)):
            a, b = rows[j][j], rows[k][j]
            rows[k] = [(a*x - b*y) % 5 for x, y in zip(rows[k], rows[j])]


def vertex(arcs, nodes, alpha, marks, exits):
    # Eliminate coordinates fixed by bounds before taking the active rows.
    loose = sorted(v for v in nodes if 0 < alpha[v] < 3)
    beta, gamma = sorted(marks), sorted(exits)
    assert len(beta) == 3 and len(gamma)*2 == 6
    matrix = [[0]*(len(loose) + len(beta)) + [1]*len(gamma)]
    for e in arcs:
        i, j = e
        slack = alpha[i] - alpha[j] + (e in marks) + 2*(e in exits)
        assert slack >= 0
        if not slack:
            matrix.append([(i == v) - (j == v) for v in loose]
                          + [int(e == f) for f in beta + gamma])
    full_rank(matrix, len(matrix[0]))


def check(core, n, split):
    a, d, z, x = range(4)
    s, t, u, w, h = range(n, n + 5)

    def out(y):
        return y + n + 5 if split else y

    old = core | {(a, d)} | {(y, a) for y in range(n) if y not in (a, z)}
    arcs = {(out(v), y) for v, y in old}
    if split:
        arcs.update((v, out(v)) for v in range(n))
    marks = {(s, u), (s, h), (out(z), x)}
    exits = {(u, t), (w, t), (out(d), t)}
    arcs.update({(s, u), (s, h), (s, z), (h, u), (u, w), (u, a)} | exits)
    nodes = set(range(out(n - 1) + 1)) | {s, t, u, w, h}
    assert marks <= arcs
    alpha = {v: 1 for v in nodes}
    alpha.update({s: 0, z: 0, out(z): 0, t: 3})
    vertex(arcs, nodes, alpha, marks, exits)
    costs = {i: {len(f & marks) for f in families(arcs, i, t, split)}
             for i in nodes - {t}}
    # A size-three packing from s proves the LP lower bound by telescoping.
    assert costs[s] == {3} and 0 in costs[u]
    assert {i for i in costs if costs[i]} == {u, s}
    success = any(0 < cost < 3 - alpha[i] for i in costs for cost in costs[i])
    # Independent permutation test in the core before adding connectors.
    want = any(set(pairwise((a,) + p + (d,))) <= core
               for l in range(1, n - 1)
               for p in permutations(set(range(n)) - {a, d}, l) if z in p)
    assert success == want
    if not split and core == {(a, z), (z, x)}:
        assert not want
        assert any(len(f & marks) == 1 for f in families(arcs, u, t, True))


def main():
    # z has exactly one departure. All other loopless arcs are optional.
    optional = [(i, j) for i in (0, 1, 3) for j in range(4) if i != j]
    for mask in product([False, True], repeat=len(optional)):
        core = {(2, 3)} | {e for bit, e in zip(mask, optional) if bit}
        for split in (False, True):
            check(core, 4, split)
    for split in (False, True):
        check({(0, 4), (4, 2), (2, 3), (3, 4), (4, 1)}, 5, split)
        check({(0, 4), (4, 2), (2, 3), (3, 1)}, 5, split)
    print("LP, active rank, path families and trail checks passed.")


if __name__ == "__main__":
    main()
