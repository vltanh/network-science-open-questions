"""Certificates for threshold frustration in signed multigraphs.

Vertices are 0,...,n-1. An edge is (u, v, sign) with sign in {-1, 1}.
The weight sequence uses the same order, with zero for an absent tie.
"""

from collections import Counter
from fractions import Fraction
from math import prod
from typing import NamedTuple


class Layer(NamedTuple):
    threshold: Fraction
    packing: dict[tuple[int, ...], Fraction]


class Certificate(NamedTuple):
    labels: tuple[int, ...]
    layers: tuple[Layer, ...]


def _check_input(n, edges, weights):
    if n < 0 or len(edges) != len(weights):
        raise ValueError("invalid order or weight vector")
    for a, b, sign in edges:
        if not (0 <= a < n and 0 <= b < n and sign in {-1, 1}):
            raise ValueError("invalid signed edge")
    if any(w < 0 or not isinstance(w, (int, Fraction)) for w in weights):
        raise ValueError("weights must be nonnegative integers or fractions")


def _path(tree, start, target):
    """Return forest edge indices on the unique path, or None if disconnected."""
    parent = {start: None}
    stack = [start]
    while stack:
        v = stack.pop()
        if v == target:
            path = []
            while v != start:
                v, i = parent[v]
                path.append(i)
            return tuple(path)
        for u, i in tree[v]:
            if u not in parent:
                parent[u] = v, i
                stack.append(u)
    return None


def certify(n, edges, weights):
    """Compute a division and rational lower certificates without optimizing over divisions."""
    _check_input(n, edges, weights)
    tree = [[] for _ in range(n)]
    cycles = []
    for i in sorted(range(len(edges)), key=weights.__getitem__, reverse=True):
        if not weights[i]:
            continue
        u, v, sign = edges[i]
        path = _path(tree, u, v)
        if path is None:
            tree[u].append((v, i))
            tree[v].append((u, i))
        elif sign * prod(edges[j][2] for j in path) < 0:
            cycles.append((i,) + path)

    labels = [0] * n
    for root in range(n):
        if labels[root]:
            continue
        labels[root] = 1
        stack = [root]
        while stack:
            u = stack.pop()
            for v, i in tree[u]:
                if not labels[v]:
                    labels[v] = labels[u] * edges[i][2]
                    stack.append(v)

    layers = []
    for t in sorted(set(weights) - {0}):
        active = [c for c in cycles if weights[c[0]] >= t]
        loads = Counter(i for c in active for i in c)
        packing = {c: Fraction(1, max(loads[i] for i in c)) for c in active}
        layers.append(Layer(Fraction(t), packing))
    return Certificate(tuple(labels), tuple(layers))


def verify(n, edges, weights, cert):
    """Check the lower and upper certificates independently of the forest construction."""
    _check_input(n, edges, weights)
    labels, layers = cert
    if len(labels) != n or any(a not in {-1, 1} for a in labels):
        raise ValueError("invalid labels")
    upper = sum(w for w, (a, b, sign) in zip(weights, edges)
                if labels[a] * labels[b] != sign)
    if [layer.threshold for layer in layers] != sorted(set(weights) - {0}):
        raise ValueError("wrong thresholds")
    lower = prev = Fraction(0)
    for t, packing in layers:
        used = Counter()
        if not isinstance(t, (int, Fraction)):
            raise ValueError("thresholds must be exact")
        for block, mass in packing.items():
            if not isinstance(mass, (int, Fraction)) or mass < 0 or len(set(block)) != len(block):
                raise ValueError("invalid mass or repeated edge")
            incidence = Counter()
            sign = 1
            for j in block:
                if not 0 <= j < len(edges) or weights[j] < t:
                    raise ValueError("edge outside the layer")
                a, b, g = edges[j]
                incidence[a] += 1
                incidence[b] += 1
                sign *= g
                used[j] += mass
            if sign != -1 or any(d % 2 for d in incidence.values()):
                raise ValueError("expected a negative even edge set")
        if any(value > 1 for value in used.values()):
            raise ValueError("packing capacity exceeded")
        lower += (t - prev) * sum(packing.values())
        prev = t
    return lower, upper
