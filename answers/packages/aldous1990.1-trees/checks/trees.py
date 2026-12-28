"""Exact checks of the tree words, discovery bijection and walk probabilities."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random


class Bipartite:
    def __init__(self, m, n):
        self.vertices = tuple(range(m + n))
        left, right = frozenset(range(m)), frozenset(range(m, m + n))
        self.side = [left] * m + [right] * n
        self.other = [right] * m + [left] * n

    def encode(self, p, root):
        live = set(self.vertices) - {root}
        first, second = [], []
        while live:
            leaf = min(live - {p[v] for v in live})
            (first if leaf in self.other[root] else second).append(p[leaf])
            live.remove(leaf)
        assert first.pop() == root
        return tuple(first), tuple(second)

    def decode(self, root, first, second):
        live = set(self.vertices) - {root}
        p = list(self.vertices)
        a, b = [*first, root], list(second)
        while live:
            leaf = min(live - set(a) - set(b))
            p[leaf] = (a if leaf in self.other[root] else b).pop(0)
            live.remove(leaf)
        assert not a and not b
        return tuple(p)

    def forests(self, s):
        """Enumerate all parent functions and reject cycles outside the roots."""
        choices = [(v,) if v in s else self.other[v] for v in self.vertices]
        for p in product(*choices):
            paths = self.paths(p, s)
            if paths is not None:
                yield p, paths

    def paths(self, p, s):
        gate = []
        for v in self.vertices:
            path = set()
            while p[v] not in s and v not in path:
                path.add(v)
                v = p[v]
            if v in path:
                return None
            gate.append(v)
        return gate, [p[v] for v in gate]

    def sample(self, root, first, second, rng):
        """Generate the branch, parent and new label conditional on the words."""
        p = self.decode(root, first, second)
        x, s = root, {root}
        state = p, rng.choice(sorted(self.side[x])), rng.choice(sorted(self.other[x]))
        while len(s) < len(p):
            draw = rng.choice(self.draws(s, x))
            paths = self.paths(state[0], s)
            e, state, _ = self.advance(s, x, state, paths, draw)
            yield e
            x = e[2]
            s.add(x)

    def draws(self, s, x):
        return [(u, v) for u, v in product(self.side[x], self.other[x])
                if u not in s or v not in s]

    def states(self, s, x):
        left, right = self.side[x], self.other[x]
        for p, paths in self.forests(s):
            _, owner = paths
            for a, b in product(left, right):
                if ((owner[a] == x and owner[b] in right) or
                        (owner[b] == x and owner[a] in left)):
                    yield (p, a, b), paths

    def advance(self, s, x, state, paths, draw):
        p, a, b = state
        gate, owner = paths
        u, v = draw
        left = self.side[x]
        if (b if owner[b] in left else a) not in s:
            mode, spare = "a", draw
        elif b in s and owner[u] in left:
            spare = b
            if u not in s or owner[v] in left:
                mode, a, b = "b", u, v
            else:
                mode, a, b = "c", v, u
        else:
            mode, a, b, spare = "c", b, u, v
        y = gate[b if owner[b] in self.side[a] else a]
        post = p[:y] + (y,) + p[y+1:]
        return (mode, p[y], y), (post, b, a), spare

    @staticmethod
    def invert(s, x, event, state, spare):
        mode, z, y = event
        q, u, t = state
        p = q[:y] + (z,) + q[y+1:]
        if mode == "a":
            return (p, t, u), spare
        if mode == "b":
            return (p, x, spare), (t, u)
        if u in s and spare in s:
            return (p, x, spare), (u, t)
        return (p, x, t), (u, spare)

    def moves(self, s, x):
        left, right = self.side[x], self.other[x]
        for y in right - s:
            yield ("a", x, y), self.draws(s, x)
            if s & right:
                for z in s & left:
                    yield ("b", z, y), s & right
        for z, y in product(s & right, left - s):
            yield ("c", z, y), right

    def occupation(self, s, x):
        """Solve the killed walk's visit equations by rational elimination."""
        seq = sorted(s)
        a = [[Fraction(v == u) - Fraction(v in self.other[u], len(self.other[u]))
              for u in seq] + [Fraction(v == x)] for v in seq]
        for i, row in enumerate(a):
            row[:] = [v / row[i] for v in row]
            for k, other in enumerate(a):
                if k != i:
                    other[:] = [v - other[i] * w for v, w in zip(other, row)]
        return {z: row[-1] for z, row in zip(seq, a)}

    def check_words(self):
        for r in self.vertices:
            a, b = self.side[r], self.other[r]
            trees = {p for p, _ in self.forests({r})}
            for u in product(a, repeat=len(b) - 1):
                for v in product(b, repeat=len(a) - 1):
                    tree = self.decode(r, u, v)
                    trees.remove(tree)
                    assert self.encode(tree, r) == (u, v)
            assert not trees

    def check_local(self):
        states = {}
        for k in range(len(self.vertices), 0, -1):
            for group in combinations(self.vertices, k):
                s = frozenset(group)
                for x in s:
                    current = states[s, x] = dict(self.states(s, x))
                    n = len(self.other[x])
                    assert len(current) == n * prod(len(self.other[v])
                                                     for v in self.vertices if v not in s)
                    draws = self.draws(s, x)
                    if not draws:
                        assert k == len(self.vertices)
                        continue
                    visits = self.occupation(s, x)
                    remaining = set()
                    for e, spares in self.moves(s, x):
                        mode, z, y = e
                        expected = 1 if mode == "a" else visits[z] - (z == x)
                        assert Fraction(len(spares), n * len(draws)) == Fraction(
                            expected, len(self.other[z]))
                        for post, spare in product(states[s | {y}, y], spares):
                            remaining.add((e, post, spare))
                    for (state, paths), d in product(current.items(), draws):
                        out = self.advance(s, x, state, paths, d)
                        remaining.remove(out)
                        assert self.invert(s, x, *out) == (state, d)
                    assert not remaining
        return states

    def check_histories(self, states, r):
        counts = defaultdict(Counter)

        def visit(s, x, state, history, initial_tree):
            if len(s) == len(self.vertices):
                counts[history][state] += 1
                assert state[0] == self.vertices
                return
            for d in self.draws(s, x):
                e, post, _ = self.advance(s, x, state, states[s, x][state], d)
                assert initial_tree[e[2]] == e[1]
                visit(s | {e[2]}, e[2], post, history + (e,), initial_tree)

        initial = states[frozenset({r}), r]
        for state in initial:
            visit(frozenset({r}), r, state, (), state[0])
        total = Fraction()
        trees = Counter()
        for history, last in counts.items():
            s, x, p = {r}, r, list(self.vertices)
            denominator, volume, expected = len(initial), 1, Fraction(1)
            for e in history:
                mode, z, y = e
                denominator *= len(self.draws(s, x))
                volume *= len(dict(self.moves(s, x))[e])
                visits = self.occupation(s, x)
                weight = 1 if mode == "a" else visits[z] - (z == x)
                expected *= Fraction(weight, len(self.other[z]))
                s.add(y)
                p[y], x = z, y
            assert last == {f: volume for f in states[frozenset(s), x]}
            assert Fraction(sum(last.values()), denominator) == expected
            trees[tuple(p)] += expected
            total += expected
        if r == 0 and self.vertices == (0, 1, 2, 3) and self.side[0] == {0, 1}:
            p = self.decode(0, (0,), (2,))
            assert p == (0, 2, 0, 0)
            for middle, prob in [("a", Fraction(1, 4)), ("b", Fraction(1, 12))]:
                history = (("a", 0, 2), (middle, 2, 1), ("b", 0, 3))
                assert Fraction(sum(counts[history].values()), 4 * 4 * 3 * 2) == prob
        assert total == 1
        assert trees == {p: Fraction(1, len(trees)) for p, _ in self.forests({r})}


def main():
    for m, n in [*product(range(1, 4), repeat=2), (1, 6), (2, 4), (3, 4)]:
        graph = Bipartite(m, n)
        graph.check_words()
        states = graph.check_local()
        if m <= 2 and n <= 3:
            for root in graph.vertices:
                graph.check_histories(states, root)
    Bipartite(4, 4).check_words()
    graph, rng = Bipartite(9, 12), Random(451)
    a = [rng.randrange(9) for _ in range(11)]
    b = [rng.randrange(9, 21) for _ in range(8)]
    p = list(graph.vertices)
    for _, z, y in graph.sample(0, a, b, rng):
        p[y] = z
    assert graph.encode(p, 0) == (tuple(a), tuple(b))
    # The printed rule assigns zero mass to the remaining discovery.
    m, n, i, j = 2, 1, 1, 1
    assert j * (n - j) == 0 and j * (m - i) == m * n - i * j
    print("Tree words, local inverses and exact walk probabilities agree.")


if __name__ == "__main__":
    main()
