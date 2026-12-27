"""Convex assignment on a hierarchy by bit scaling and residual cycles."""

from collections import Counter
from dataclasses import dataclass


@dataclass(frozen=True)
class Arc:
    tail: object
    head: object
    price: int
    move: tuple = ()


def potential_or_cycle(edges):
    """A zero-cost artificial source reaches every active node."""
    distance = {node: 0 for edge in edges for node in (edge.tail, edge.head)}
    prior = {}
    if not distance:
        return {}, ()
    for _ in distance:
        last = None
        for edge in edges:
            bound = distance[edge.tail] + edge.price
            if distance[edge.head] > bound:
                distance[edge.head] = bound
                prior[edge.head] = edge
                last = edge.head
        if last is None:
            return distance, ()
    for _ in distance:
        last = prior[last].tail
    cycle = []
    node = last
    while True:
        cycle.append(prior[node])
        node = prior[node].tail
        if node == last:
            break
    if sum(e.price for e in cycle) >= 0:
        raise ArithmeticError("The extracted cycle is not negative")
    return {}, cycle


def histogram(vertices, labels):
    return Counter(labels[v] for v in vertices)


def cluster_order(tree):
    return sorted(tree.coefficient, key=lambda s: (len(s), sorted(s)))


class Assignment:
    """The block quotas are the histogram of the initial assignment."""

    def __init__(self, tree, fees, blocks):
        self.vertices = tree.vertices
        self.labels = range(blocks)
        self.groups = cluster_order(tree)
        self.weight = [tree.coefficient[group] for group in self.groups]
        self.fees = fees
        self.paths = {v: [s for s, group in enumerate(self.groups) if v in group]
                      for v in self.vertices}
        self.up = []
        for s, group in enumerate(self.groups):
            chain = self.paths[min(group)]
            index = chain.index(s)
            self.up.append(chain[index + 1] if index + 1 < len(chain) else None)

    def cost(self, assignment, fees, weight):
        linear = sum(fees[v][assignment[v]] for v in self.vertices)
        return linear + sum(c * sum(x * x for x in histogram(group, assignment).values())
                            for c, group in zip(weight, self.groups))

    def edges(self, assignment, fees, weight):
        # Ordinary vertices are integers. Each hierarchy node is a pair.
        for v in self.vertices:
            bottom = self.paths[v][0] if self.paths[v] else None
            for i in self.labels:
                yield Arc(v, (i, bottom), fees[v][i], (v, i))
                if assignment[v] == i:
                    yield Arc((i, bottom), v, -fees[v][i])
        for s, group in enumerate(self.groups):
            counts = histogram(group, assignment)
            for i in self.labels:
                x = counts[i]
                base, parent = (i, s), (i, self.up[s])
                yield Arc(base, parent, weight[s] * (2*x + 1))
                yield Arc(parent, base, weight[s] * (1 - 2*x))

    def solve(self, start):
        # Removing each row minimum makes the scaled coefficients nonnegative.
        work = dict(start)
        quota = histogram(self.vertices, start)
        nonnegative = {}
        for v in self.vertices:
            low = min(self.fees[v])
            nonnegative[v] = [entry - low for entry in self.fees[v]]
        largest = max([1] + self.weight + [max(row) for row in nonnegative.values()])
        for bit in reversed(range(largest.bit_length())):
            weight = [w >> bit for w in self.weight]
            fees = {v: [entry >> bit for entry in row] for v, row in nonnegative.items()}
            price = self.cost(work, fees, weight)
            budget = len(self.vertices) + len(self.groups) * len(self.vertices)**2
            while True:
                dist, cycle = potential_or_cycle(list(self.edges(work, fees, weight)))
                if not cycle:
                    break
                for edge in cycle:
                    if edge.move:
                        v, i = edge.move
                        work[v] = i
                new = self.cost(work, fees, weight)
                if histogram(self.vertices, work) != quota or new >= price or budget == 0:
                    raise ArithmeticError("Invalid improving circulation")
                price = new
                budget -= 1
        pi = [dist.get((i, None), 0) for i in self.labels]
        tau = [[dist[i, parent] - dist[i, s] for i in self.labels]
               for s, parent in enumerate(self.up)]
        return work, pi, tau
