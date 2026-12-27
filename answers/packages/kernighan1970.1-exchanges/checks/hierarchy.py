"""Exact quartet recognition and deletion for symmetric integer matrices."""

from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Hierarchy:
    vertices: tuple
    twice_offset: dict
    coefficient: dict

    def check(self, w):
        """Check every off-diagonal entry and the nesting relations."""
        sets = self.coefficient
        if any(not s or not s.issubset(self.vertices) or sets[s] <= 0 for s in sets):
            raise ValueError("Invalid cluster or weight")
        for s, t in combinations(sets, 2):
            if not (s <= t or t <= s or s.isdisjoint(t)):
                raise ValueError("Crossing clusters")
        for u, v in combinations(self.vertices, 2):
            shared = sum(c for s, c in sets.items() if u in s and v in s)
            if self.twice_offset[u] + self.twice_offset[v] - 2 * shared != 2 * w[u][v]:
                raise ValueError("Incorrect representation")


def validate(w):
    if any(len(row) != len(w) for row in w):
        raise ValueError("Expected a square matrix")
    for u, row in enumerate(w):
        for v, weight in enumerate(row):
            if type(weight) is not int or w[v][u] != weight:
                raise ValueError("Expected symmetric integer costs")


def violated(w, a, b, c, d):
    sums = sorted((w[a][b] + w[c][d], w[a][c] + w[b][d], w[a][d] + w[b][c]))
    return sums[2] > sums[1]


def _spanning(points, similarity):
    """Prim's algorithm with largest available similarity first."""
    if not points:
        return []
    keys = {v: (similarity[points[0], v], points[0]) for v in points[1:]}
    edges = []
    while keys:
        v = max(keys, key=keys.get)
        weight, u = keys.pop(v)
        edges.append((weight, u, v))
        for other in keys:
            keys[other] = max(keys[other], (similarity[v, other], v))
    return edges


def _obstruction(points, similarity, edges, root):
    neighbors = {v: [] for v in points}
    for weight, u, v in edges:
        neighbors[u].append((v, weight))
        neighbors[v].append((u, weight))
    for start in points:
        stack = [(start, None, None)]
        while stack:
            u, previous, low = stack.pop()
            for v, edge in neighbors[u]:
                if v == previous:
                    continue
                floor = edge if low is None else min(low, edge)
                if similarity[start, v] < floor:
                    # The first failed comparison along the path gives a triangle.
                    return (root, start, u, v)
                stack.append((v, u, floor))
    return None


def _clusters(points, edges, baseline):
    """Record the positive increments of the Kruskal components."""
    parts = {v: frozenset([v]) for v in points}
    levels = {}
    penalties = {}

    def close(part, lower):
        if part in levels and levels[part] > lower:
            penalties[part] = levels[part] - lower

    for value, u, v in sorted(edges, reverse=True):
        left, right = parts[u], parts[v]
        close(left, value)
        close(right, value)
        union = left | right
        levels[union] = value
        for x in union:
            parts[x] = union
    if points:
        close(parts[points[0]], baseline)
    return penalties


def analyze(w, vertices):
    """Return a representation or a violating quartet in quadratic arithmetic work."""
    vertices = tuple(vertices)
    if not vertices:
        return Hierarchy((), {}, {})
    root, *points = vertices
    similarity = {(u, v): w[u][root] + w[v][root] - w[u][v]
                  for u in points for v in points if u != v}
    edges = _spanning(points, similarity)
    witness = _obstruction(points, similarity, edges, root)
    if witness is not None:
        return witness
    baseline = min(similarity.values(), default=0)
    offset = {root: baseline}
    offset.update({u: 2 * w[u][root] - baseline for u in points})
    return Hierarchy(vertices, offset, _clusters(points, edges, baseline))


def find_deletion(w, limit=None, uncovered=None):
    """Minimize deletions, optionally covering every profitable swap by a touched block."""
    validate(w)
    size = len(w)
    if limit is None:
        limit = size
    if type(limit) is not int or limit < 0:
        raise ValueError("Expected a nonnegative deletion limit")

    def search(budget):
        stack = [frozenset()]
        while stack:
            removed = stack.pop()
            result = analyze(w, (v for v in range(size) if v not in removed))
            if isinstance(result, Hierarchy):
                # Further deletions preserve the hierarchy. For an uncovered swap,
                # it suffices to choose its endpoint as representative of either block.
                pair = uncovered(removed) if uncovered is not None else None
                if pair is None:
                    return tuple(sorted(removed)), result
                result = pair
            if len(removed) < budget:
                stack.extend(removed | {v} for v in result)
        return None

    for budget in range(min(size, limit) + 1):
        found = search(budget)
        if found is not None:
            return found
    return None
