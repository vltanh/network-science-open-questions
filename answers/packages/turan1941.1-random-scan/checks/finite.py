"""Exhaustive small graph tests for the random scan and its finite witnesses."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial


def bits(mask):
    while mask:
        edge = mask & -mask
        yield edge
        mask ^= edge


class Graph:
    def __init__(self, n, red, blue):
        self.edge = {e: 1 << i for i, e in enumerate(combinations(range(n), 2))}
        self.full = (1 << len(self.edge)) - 1
        self.cells = [
            [sum(self.edge[e] for e in combinations(u, 2))
             for u in combinations(range(n), k)] for k in (red, blue)
        ]
        self.bad = [frozenset((c, f) for c in range(2) for f in self.cells[c]
                              if state & f == c * f)
                    for state in range(self.full + 1)]
        self.move = [{} for _ in self.bad]
        for state, bad in enumerate(self.bad):
            for v in self.edge.values():
                after = self.bad[state ^ v]
                change = any(v & f for _, f in bad) and not any(v & f for _, f in after)
                result = state ^ v if change else state
                assert change == (after < bad)
                assert self.bad[result] <= bad
                self.move[state][v] = result

    def blocker(self, state, v, c):
        return next((f for f in self.cells[1 - c]
                     if f & v and state & (f ^ v) == (1 - c) * (f ^ v)), None)


def rate(g, p):
    """Exact initial and terminal success probabilities with a uniform visit order."""
    m = len(g.edge)
    a, b = p.numerator, p.denominator
    dist = {(g.full, s): a ** s.bit_count() * (b - a) ** (m - s.bit_count())
            for s in range(g.full + 1)}
    initial = Fraction(sum(w for (_, s), w in dist.items() if not g.bad[s]), b**m)
    for _ in range(m):
        histogram = Counter()
        for (remaining, s), weight in dist.items():
            for v in bits(remaining):
                histogram[remaining ^ v, g.move[s][v]] += weight
        dist = histogram
    total = factorial(m) * b**m
    assert sum(dist.values()) == total
    final = Fraction(sum(w for (_, s), w in dist.items() if not g.bad[s]), total)
    return initial, final


def trace(g, states, rank, t, p, c, root):
    """Select a canonical cause for each requested label and return its closure."""
    cells, children, descendants = {}, {}, {}

    def visit(label, blue, f):
        if label in cells:
            assert cells[label] == (blue, f)
            return
        cells[label] = blue, f
        children[label] = []
        stop = rank[label]
        closure = {label}
        for w in bits(f):
            if not t <= rank[w] < stop:
                continue
            before = states[rank[w]]
            if blue:
                if bool(states[t] & w) != c:
                    continue
                assert before ^ states[rank[w] + 1] == w
                source = next(u for u in g.cells[c] if w & u and before & u == c * u)
            else:
                if g.blocker(states[t], w, c):
                    continue
                source = g.blocker(before, w, c)
                assert source
            children[label].append(w)
            visit(w, not blue, source)
            closure.update(descendants[w])
        descendants[label] = closure

    assert rank[None] == p
    visit(None, False, root)
    return cells, children, descendants


def truncate(graph, rank, h):
    cells, children, descendants = graph
    if len(cells) < h:
        return True, cells
    origin = min((v for v, closure in descendants.items() if len(closure) >= h),
                 key=rank.__getitem__)
    kept = {origin}
    for w in children[origin]:
        kept.update(descendants[w])
        if len(kept) >= h:
            break
    return False, {None if v == origin else v: cells[v] for v in kept}


def tests(g, early_states, rank, t, p, c, h, final, cells):
    """Check the predicates of the finite count without consulting any late states."""
    initial, early = early_states[0], early_states[t]
    assert None in cells
    assert len({f for _, f in cells.values()}) == len(cells)
    if final:
        assert not cells[None][0] and len(cells) < h
    else:
        assert h <= len(cells) < 2 * h
    for q, (blue, f) in cells.items():
        if blue:
            assert f in g.cells[1 - c]
            assert all(bool(initial & v) != c for v in bits(f) if rank[v] >= p)
            assert sum(rank[v] >= t and bool(initial & v) == c for v in bits(f)) >= 2
            if q is not None:
                assert all(bool(early & v) != c for v in bits(f) if v not in cells)
        else:
            assert f in g.cells[c] and initial & f == early & f == c * f
            if q is not None or final:
                assert all(g.blocker(early_states[min(rank[v], t)], v, c)
                           for v in bits(f) if v not in cells and rank[v] < rank[q])
        if q is not None:
            assert q & f and t <= rank[q] < p and bool(initial & q) == c
            assert any(q & u and rank[q] < rank[r] and other != blue
                       for r, (other, u) in cells.items())
            if blue:
                assert any(v in cells and not cells[v][0] and rank[v] < rank[q]
                           for v in bits(f))
            assert all(rank[q] <= rank[v] for v in bits(f)
                       if v in cells and cells[v][0] == blue)


def check_trace(g, states, order, t, p, c, root):
    rank = {v: i for i, v in enumerate(order)}
    rank[None] = p
    graph = trace(g, states, rank, t, p, c, root)
    for h in range(2, len(graph[0]) + 2):
        final, cells = truncate(graph, rank, h)
        tests(g, states[:t + 1], rank, t, p, c, h, final, cells)
    return graph


def exhaustive():
    g = Graph(4, 3, 3)
    initial_edge, *others = g.edge.values()
    for perm in permutations(others):
        # Vertex relabelling sends every possible first pair to the initial edge.
        order = (initial_edge, *perm)
        for x in range(g.full + 1):
            states = [x]
            permanent = g.full
            for p in range(len(order)):
                if any(not (f & permanent) for f in g.cells[0]):
                    break
                for c, root in g.bad[states[p]]:
                    for t in range(p + 1):
                        check_trace(g, states, order, t, p, c, root)
                states.append(g.move[states[p]][order[p]])
                permanent ^= order[p]


def repeated_cause():
    g = Graph(5, 3, 3)
    e = g.edge
    x = e[0, 2] | e[2, 4]
    order = [e[1, 2], e[0, 1], e[1, 4]]
    order.extend(bits(g.full ^ sum(order)))
    states = [x]
    for v in order[:3]:
        states.append(g.move[states[-1]][v])
    root = e[0, 1] | e[1, 4] | e[0, 4]
    assert (0, root) in g.bad[states[3]]
    graph = check_trace(g, states, order, 0, 3, 0, root)
    assert graph[1][e[0, 1]] == graph[1][e[1, 4]] == [e[1, 2]]


def finite_average(u):
    """The exact finite count on four vertices when the visited probability is u."""
    g = Graph(4, 3, 3)
    mean = Fraction()
    for visited in range(g.full + 1):
        p = visited.bit_count()
        mass = u ** p * (1 - u) ** (6 - p)
        if any((f & visited).bit_count() >= 2 for f in g.cells[0]):
            mean += mass
            continue
        # A matching of visited pairs precludes blockers in a retained fragment.
        # No two visited pairs can affect the same triangle, in either time interval.
        count = sum(all(g.blocker(s, v, c) for v in bits(f & visited))
                    for s, bad in enumerate(g.bad) for c, f in bad)
        mean += mass * count / 64
    assert mean == 1 - Fraction(9, 4) * u * (1 - u)**4
    return mean


if __name__ == "__main__":
    exhaustive()
    repeated_cause()
    for i in range(8):
        finite_average(Fraction(i, 7))
    assert finite_average(Fraction(1, 5)) == Fraction(2549, 3125)
    assert rate(Graph(5, 3, 3), Fraction(1, 2)) == (Fraction(3, 256), Fraction(12641, 30720))
    assert rate(Graph(5, 3, 4), Fraction(2, 3)) == (Fraction(26464, 59049), Fraction(57449, 59049))
    print("The trace tests, finite average and exact scan probabilities passed.")
