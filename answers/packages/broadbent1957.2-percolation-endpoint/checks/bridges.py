"""Exact finite checks for deletion, continuation types and growth bounds."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod


def bond(x, y):
    return ((x, y), (y, x))


def arc(x, y):
    return ((x, y),)


def adjacency(edges):
    out = defaultdict(list)
    for i, choices in enumerate(edges):
        for x, y in choices:
            out[x].append((i, y))
            out[y]
    return out


def walks(out, root, banned=None):
    """Enumerate simple walks, distinguishing parallel bonds by index."""
    def visit(x, seen, path):
        yield path, x
        for i, y in out[x]:
            if i != banned and y not in seen:
                yield from visit(y, seen | {y}, path + (i,))

    return list(visit(root, {root}, ()))


def reachable(out, opened):
    def flood(x):
        seen, queue = {x}, [x]
        while queue:
            for i, y in out[queue.pop()]:
                if i in opened and y not in seen:
                    queue.append(y)
                    seen.add(y)
        return seen

    return {x: flood(x) for x in out}


def deletion_test(edges):
    out = adjacency(edges)
    indices = range(len(edges))
    witnesses = {}
    for i, choices in enumerate(edges):
        other = set()
        for x, y in choices:
            paths = [P for P, v in walks(out, x, i) if v == y]
            if not paths:
                break
            other.update(min(paths, key=len))
        else:
            witnesses[i] = other
    assert witnesses
    blocks = {i: W | {i} for i, W in witnesses.items()}
    g = max(map(len, blocks.values()))
    overlap = max(sum(bool(A & B) for B in blocks.values()) for A in blocks.values())
    paths = set(P for x in out for P, _ in walks(out, x))
    tallies = defaultdict(Counter)
    parameters = [Q(1, 2), Q(3, 4)]
    for state in product(range(3), repeat=len(edges)):
        # 0 closed, 1 open and low, 2 open and high.
        opened = {i for i in indices if state[i]}
        erased = {i for i, W in witnesses.items()
                  if state[i] == 2 and all(state[j] == 1 for j in W)}
        retained = opened - erased
        assert reachable(out, opened) == reachable(out, retained)
        available = [P for P in paths if retained.issuperset(P)]
        for p in parameters:
            a, b = p.numerator, p.denominator
            weight = a**len(opened) * (2*(b-a))**state.count(0)
            for P in available:
                tallies[p][P] += weight
    for p in parameters:
        denominator = (2*p.denominator)**len(edges)
        discount = 1 - Q(1, 2)**g * p**(g-1) / overlap
        assert tallies[p][()] == denominator
        for P in paths:
            count = sum(i in witnesses for i in P)
            assert Q(tallies[p][P], denominator) <= p**len(P) * discount**count


def exits_test():
    edges = [bond(0, 1), bond(1, 2), arc(2, 0), bond(2, 3),
             arc(3, 4), arc(1, 4), bond(4, 5), bond(4, 5), arc(5, 6)]
    out = adjacency(edges)
    bridges = {3}
    gates = bridges | {4, 5, 8}
    states = [(v, None) for v in out] + [(v, 3) for v in (2, 3)]
    paths = {v: walks(out, *v) for v in states}
    exits = defaultdict(list)
    for v, family in paths.items():
        for P, y in family:
            if P and P[-1] in gates and gates.isdisjoint(P[:-1]):
                dest = (y, P[-1] if P[-1] in bridges else None)
                exits[v].append((P, dest))
        split = [P for P, _ in family if gates.isdisjoint(P)]
        split.extend(P + R for P, dest in exits[v] for R, _ in paths[dest])
        assert sorted(split) == sorted(P for P, _ in family)
    for p in (Q(1, 3), Q(1, 2), Q(4, 5)):
        f = {v: sum(p**len(P) for P, _ in family) for v, family in paths.items()}
        for x, y in edges[3]:
            assert f[x, 3] == (f[x, None] - p*f[y, None]) / (1-p*p)
        cap = len(gates)
        u = {v: [Q(0)]*(cap+1) for v in states}
        for bits in product((0, 1), repeat=len(edges)):
            mass = p**sum(bits) * (1-p)**bits.count(0)
            for v, family in paths.items():
                k = max(len(gates.intersection(P)) for P, _ in family
                        if all(bits[i] for i in P))
                for j in range(k+1):
                    u[v][j] += mass
        for v in states:
            assert u[v][0] == 1
            assert sum(p**len(P)*f[y] for P, y in exits[v]) <= f[v]
            for k in range(cap):
                miss = prod(1 - p**len(P)*u[y][k] for P, y in exits[v])
                assert u[v][k+1] <= 1-miss
                budget = min(f.values()) * (1 + (1-p)*(k+1))
                assert u[v][k+1] <= 2*f[v]/(f[v]+budget)


def triangle_tree(depth, hanging):
    """Cubic tree with a pendant triangle at each vertex, or a tree of triangles."""
    edges = []
    frontier = [0]
    fresh = 1
    for _ in range(depth):
        outer = []
        for x in frontier:
            if hanging:
                branches = 3 if x == 0 else 2
                for _ in range(branches):
                    edges.append(bond(x, fresh))
                    outer.append(fresh)
                    fresh += 1
            copies = 2 if x == 0 and not hanging else 1
            for _ in range(copies):
                edges.extend((bond(x, fresh), bond(x, fresh+1), bond(fresh, fresh+1)))
                if not hanging:
                    outer.extend((fresh, fresh+1))
                fresh += 2
        frontier = outer
    return adjacency(edges)


def growth_test():
    depth = 6
    dangling = Counter(len(P) for P, _ in walks(triangle_tree(depth, True), 0))
    linked = Counter(len(P) for P, _ in walks(triangle_tree(depth, False), 0))
    for n in range(depth+1):
        def tree(k):
            return 0 if k < 0 else (1 if k == 0 else 3*2**(k-1))

        assert dangling[n] == tree(n) + 2*tree(n-1) + 2*tree(n-2)
        if n >= 3:
            assert linked[n] == 2*(linked[n-1]+linked[n-2])
    # The reciprocal growth rate of the linked example is below 3/8.
    # Its mean number of reachable children there is still below one.
    t = Q(3, 8)
    assert 2*(t+t*t) > 1 > 2*(t+t*t-t**3)


if __name__ == "__main__":
    deletion_test([bond(0, 1), bond(0, 2), bond(1, 2),
                   bond(1, 3), bond(2, 3), bond(3, 4)])
    deletion_test([bond(0, 1), arc(0, 2), arc(2, 1), arc(1, 3),
                   arc(3, 0), arc(2, 3), arc(2, 3)])
    exits_test()
    growth_test()
    print("Deletion, bridge suppression, first exits and walk growth passed.")
