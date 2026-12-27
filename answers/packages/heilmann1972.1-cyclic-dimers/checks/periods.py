"""Maximum-density matchings of finite-range periodic graphs.

A displacement (i, j, u) stands for { (i, x), (j, x + u) } for all cells x.
Include either orientation. Multiplicities and weights do not affect size.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd

import networkx as nx


Vector = tuple[int, ...]
Edge = tuple[int, int, Vector]


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def two_part(v):
    """Largest power of two dividing every entry, or zero for the zero vector."""
    g = gcd(*v)
    return g & -g


def index(d, generators):
    """Index of a full-rank row lattice by integer row operations."""
    rows = [list(g) for g in generators]
    answer = 1
    for col in range(d):
        if col >= len(rows):
            raise ValueError("periods must span the cell space")
        for j in range(col + 1, len(rows)):
            while rows[j][col]:
                m = rows[col][col] // rows[j][col]
                rows[col], rows[j] = rows[j], sub(rows[col], (m*t for t in rows[j]))
        if not rows[col][col]:
            raise ValueError("periods must span the cell space")
        answer *= abs(rows[col][col])
    return answer


@dataclass(frozen=True)
class Rule:
    order: int
    pairs: tuple[Edge, ...]
    cycles: tuple[tuple[Edge, ...], ...]
    holes: tuple[int, ...]
    moduli: Vector

    @property
    def density(self):
        return Fraction(self.order - len(self.holes), 2 * self.order)

    def direction(self, cycle):
        v = gain(cycle)
        return min((two_part((t,)), i) for i, (t, d) in enumerate(zip(v, self.moduli))
                   if t and (d == 0 or t % d))

    def period(self):
        p = 1
        for cycle in self.cycles:
            p = max(p, 2 * self.direction(cycle)[0])
        return p

    def outgoing(self, x):
        """Yield the chosen edges whose designated first endpoint is in cell x."""
        yield from self.pairs
        for cycle in self.cycles:
            m, i = self.direction(cycle)
            offset = x[i]
            for j, e in enumerate(cycle):
                if (offset // m + j) % 2 == 0:
                    yield e
                offset -= e[2][i]


def gain(path):
    return tuple(map(sum, zip(*(e[2] for e in path), strict=True)))


def matching(g):
    """Return a symmetric mate dictionary."""
    pairs = nx.max_weight_matching(g, maxcardinality=True)
    return {u: v for i, j in pairs for u, v in ((i, j), (j, i))}


class Pattern:
    def __init__(self, order, dimension, edges):
        if min(order, dimension) < 1:
            raise ValueError("order and dimension must be positive")
        self.order, self.d = order, dimension
        self.zero = (0,) * dimension
        self.graph = nx.Graph()
        self.graph.add_nodes_from(range(order))
        self.edges = set()
        self.shift = {}
        for i, j, u in edges:
            u = tuple(u)
            if not (0 <= i < order and 0 <= j < order and len(u) == dimension
                    and all(isinstance(t, int) for t in u)):
                raise ValueError("invalid displacement")
            if i == j and not any(u):
                raise ValueError("an edge must join distinct sites")
            r = sub(self.zero, u)
            self.edges.add(min((i, j, u), (j, i, r)))
            self.shift.setdefault((i, j), u)
            self.shift.setdefault((j, i), r)
            if i != j:
                self.graph.add_edge(i, j)

    def edge(self, i, j):
        return (i, j, self.shift[i, j])

    def generators(self, comp):
        potential = {min(comp): self.zero}
        for i, j in nx.bfs_edges(self.graph.subgraph(comp), min(comp)):
            potential[j] = add(potential[i], self.shift[i, j])
        for i, j, u in self.edges:
            if i in comp and j in comp:
                v = sub(add(potential[i], u), potential[j])
                if any(v):
                    yield v

    def barriers(self):
        """Enumerate the terms in the exact period formula. Exponential in order."""
        for mask in range(1 << self.order):
            keep = {i for i in self.graph if not mask >> i & 1}
            value = -mask.bit_count()
            winding = []
            for comp in nx.connected_components(self.graph.subgraph(keep)):
                if len(comp) % 2:
                    gen = list(self.generators(comp))
                    if gen:
                        winding.append(gen)
                    else:
                        value += 1
            yield value, winding

    def threshold(self):
        """Return the bulk density and the eventual scalar period divisor."""
        rows = list(self.barriers())
        deficit = max(b for b, _ in rows)
        p = max((2 * min(map(two_part, gen))
                 for b, wind in rows if b == deficit for gen in wind), default=1)
        return Fraction(self.order - deficit, 2 * self.order), p

    def torus(self, periods):
        """Exact matching size on a quotient, with collapsed loops omitted."""
        periods = [tuple(g) for g in periods]
        if any(len(g) != self.d or any(not isinstance(t, int) for t in g)
               for g in periods):
            raise ValueError("invalid period")
        cells = index(self.d, periods)
        deficit = 0
        for b, wind in self.barriers():
            miss = b * cells
            for gen in wind:
                count = index(self.d, periods + gen)
                if (cells // count) % 2:
                    miss += count
            deficit = max(deficit, miss)
        paired = self.order * cells - deficit
        assert paired % 2 == 0
        return paired // 2

    def exposed_path(self, g, start, end):
        """An even path whose vertex deletion leaves a perfect matching."""
        if start == end:
            return []
        first = matching(g.subgraph(set(g) - {end}))
        second = matching(g.subgraph(set(g) - {start}))
        assert len(first) == len(second) == len(g) - 1
        path = []
        v = start
        while v != end:
            w = (first if len(path) % 2 == 0 else second)[v]
            path.append(self.edge(v, w))
            v = w
        return path

    def winding_cycle(self, comp, moduli):
        """Find a nonzero odd cycle with perfectly matchable complement."""
        g = self.graph.subgraph(comp)
        root = min(comp)
        mate = matching(g.subgraph(comp - {root}))
        potential = {root: self.zero}

        def closes(ear):
            i, j = ear[0][0], ear[-1][1]
            v = sub(add(potential[i], gain(ear)), potential[j])
            return any(t and (d == 0 or t % d) for t, d in zip(v, moduli))

        def close(ear):
            i, j = ear[0][0], ear[-1][1]
            return tuple(ear + self.exposed_path(g.subgraph(potential), j, i))

        while len(potential) < len(g):
            i, z = next((i, j) for i in potential for j in g[i] if j not in potential)
            other = matching(g.subgraph(comp - {z}))
            ear = [self.edge(i, z)]
            while z not in potential:
                u = mate[z]
                ear.extend((self.edge(z, u), self.edge(u, other[u])))
                z = other[u]
            if closes(ear):
                return close(ear)
            for i, j, u in ear[:-1]:
                potential[j] = add(potential[i], u)
        for e in sorted(self.edges):
            if e[0] in comp and e[1] in comp and closes([e]):
                return close([e])
        raise AssertionError("component is balanced")

    def optimum(self, modulus=0):
        """Bulk rule, or a rule for a product of cyclic groups of power-of-two orders."""
        if modulus == 0:
            moduli = self.zero
        else:
            moduli = (modulus,)*self.d if isinstance(modulus, int) else tuple(modulus)
            if len(moduli) != self.d or any(d < 1 or d & (d - 1) for d in moduli):
                raise ValueError("each cyclic order must be a power of two")
        g = self.graph
        size = len(matching(g))
        exposed = {i for i in g if len(matching(g.subgraph(set(g) - {i}))) == size}
        boundary = {j for i in exposed for j in g[i]} - exposed
        comps = list(nx.connected_components(g.subgraph(exposed)))
        owners = {v: i for i, comp in enumerate(comps, self.order) for v in comp}

        def balanced(comp):
            return all(all(t == 0 or (d and t % d == 0) for t, d in zip(v, moduli))
                       for v in self.generators(comp))

        incidence = nx.Graph()
        ends = {}
        for v in boundary:
            for w in g[v]:
                if w in exposed:
                    ends[v, owners[w]] = w
        flags = [balanced(c) for c in comps]
        for v, i in ends:
            incidence.add_edge(v, i, weight=int(flags[i - self.order]))
        assigned = matching(incidence)
        assert all(v in assigned for v in boundary)

        def cover(part):
            mate = matching(g.subgraph(part))
            assert len(mate) == len(part)
            return [self.edge(v, w) for v, w in mate.items() if v < w]

        pairs = cover(set(g) - exposed - boundary)
        cycles, holes = [], []
        for i, comp in enumerate(comps, self.order):
            if i in assigned:
                v = assigned[i]
                w = ends[v, i]
                pairs.append(self.edge(v, w))
                pairs.extend(cover(comp - {w}))
            elif flags[i - self.order]:
                w = min(comp)
                holes.append(w)
                pairs.extend(cover(comp - {w}))
            else:
                cycle = self.winding_cycle(comp, moduli)
                cycles.append(cycle)
                pairs.extend(cover(comp - {e[0] for e in cycle}))
        return Rule(self.order, tuple(pairs), tuple(cycles), tuple(holes), moduli)
