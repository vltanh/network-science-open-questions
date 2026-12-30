"""Exact edge projections and walk column tests. Requires Python 3.11 or later."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import product


def add(v, a, u):
    """Accumulate a*u in the sparse rational vector v."""
    for j, x in u.items():
        y = v.get(j, 0) + a * x
        if y:
            v[j] = y
        elif j in v:
            del v[j]


class Span:
    """Echelon form tracking the coefficients of distinguished columns."""

    def __init__(self):
        self.rows = {}

    def insert(self, v, tag=None):
        v = v.copy()
        t = {} if tag is None else {tag: Q(1)}
        while v:
            i = min(v)
            if i not in self.rows:
                a = v[i]
                self.rows[i] = ({k: x/a for k, x in v.items()},
                                {k: x/a for k, x in t.items()})
                return None
            row, coeff = self.rows[i]
            a = -v[i]
            add(v, a, row)
            add(t, a, coeff)
        return t


class Walks:
    """One lift of every root edge. A step records side and destination edge."""

    def __init__(self, edges, finite=False):
        self.edges = tuple(edges)
        self.finite = finite
        self.stars = defaultdict(list)
        for i, edge in enumerate(edges):
            for side, u in enumerate(edge):
                self.stars[side, u].append(i)
        self.symbols = sorted({(s, len(star)) for (s, _), star in self.stars.items()}
                              | {(0, 0), (1, 0)})
        self.identity = {(i, ()): Q(1) for i in range(len(edges))}

    def step(self, root, walk, side, target):
        """Move through the shared endpoint, cancelling any immediate return."""
        if self.finite:
            return () if target == root else ((0, target),)
        if walk and walk[-1][0] == side:
            walk = walk[:-1]
        origin = walk[-1][1] if walk else root
        return walk if target == origin else walk + ((side, target),)

    def apply(self, letter, col):
        side, degree = letter
        out = defaultdict(Q)
        for (r, walk), x in col.items():
            j = walk[-1][1] if walk else r
            star = self.stars[side, self.edges[j][side]]
            if degree == 0:
                out[r, walk] += x
                z = -x / len(star)
            elif len(star) == degree:
                z = x / degree
            else:
                continue
            for k in star:
                out[r, self.step(r, walk, side, k)] += z
        return {i: x for i, x in out.items() if x}

    def check(self):
        for s in (0, 1):
            letters = [l for l in self.symbols if l[0] == s]
            cols = {l: self.apply(l, self.identity) for l in letters}
            total = {}
            for v in cols.values():
                add(total, 1, v)
            assert total == self.identity
            for a, b in product(letters, repeat=2):
                assert self.apply(a, cols[b]) == (cols[a] if a == b else {})

    def forbidden(self, keep, limit):
        """Generate defective words up to length limit, or to closure if None."""
        if limit is None and not self.finite:
            raise ValueError("Specify a finite truncation on the cover")
        spans = [Span(), Span()]
        spans[0].insert(self.identity)
        layer = [(False, self.identity)]
        depth = 0
        while layer and (limit is None or depth < limit):
            depth += 1
            following = []
            for defect, v in layer:
                for symbol in self.symbols:
                    bad = defect or symbol not in keep
                    w = self.apply(symbol, v)
                    if spans[bad].insert(w) is None:
                        following.append((bad, w))
            layer = following
        return spans[1]

    def character(self, a, b, limit=None):
        d = self.forbidden({(0, a), (1, b)}, limit)
        return d.insert(self.identity) is None

    def polynomial(self, left, right, radius=None):
        """Return low-to-high monic coefficients, or () for no detected relation."""
        if len(set(left)) != 2 or len(set(right)) != 2:
            raise ValueError("Choose distinct spectra")
        keep = {(i, a) for i, values in enumerate((left, right)) for a in values}
        p, q = (0, max(left)), (1, max(right))
        d = self.forbidden(keep, None if radius is None else 2*radius+1)
        v = self.apply(p, self.identity)
        for j in range(len(self.edges)**2+1 if radius is None else radius+1):
            t = d.insert(v, j)
            if t is not None:
                assert t[j] == 1
                return tuple(t.get(i, Q(0)) for i in range(j+1))
            v = self.apply(p, self.apply(q, v))
        assert radius is not None
        return ()


def evaluate(g, x):
    return sum(a * x**j for j, a in enumerate(g))
