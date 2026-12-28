"""Finite tests for cut trimming and the graphs used in the universal curve."""

from collections import Counter, defaultdict
from itertools import combinations, product


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def connected(vertices, edges):
    reached = {next(iter(vertices))}
    while True:
        larger = reached.union(*(set(e) for e in edges if reached.intersection(e)))
        if larger == reached:
            return reached == set(vertices)
        reached = larger


def width(edges, subset):
    return sum((x in subset) != (y in subset) for x, y in edges)


def powerset(items):
    items = list(items)
    for n in range(len(items) + 1):
        for s in combinations(items, n):
            yield frozenset(s)


def trimmed(edges, family, bound):
    sets = list(family)
    target = set.union(set(), *sets)
    while True:
        for i, j in combinations(range(len(sets)), 2):
            a, b = sets[i], sets[j]
            if a & b:
                if width(edges, a - b) <= bound:
                    sets[i] = a - b
                else:
                    require(width(edges, b - a) <= bound, "neither subtraction works")
                    sets[j] = b - a
                break
        else:
            break
    require(set.union(set(), *sets) == target, "lost coverage")
    require(all(t <= s and width(edges, t) <= bound for s, t in zip(family, sets)), "cut bound")
    require(sum(map(len, sets)) == len(target), "overlap")


def check_cuts():
    vertices = range(4)
    pairs = list(combinations(vertices, 2))
    subsets = list(powerset(vertices))
    for edges in powerset(pairs):
        w = {t: width(edges, t) for t in subsets}
        for a, b in product(subsets, repeat=2):
            surplus = 2 * sum(bool(set(e) & (a & b)) and not set(e) <= (a | b) for e in edges)
            require(w[a] + w[b] == w[a - b] + w[b - a] + surplus, "edge formula")
        for family in combinations([s for s in subsets if w[s] <= 3], 3):
            trimmed(edges, family, 3)
    trimmed([(0, 1), (1, 2), (1, 2), (2, 0)], [{0, 1}, {1, 2}, {0, 2}], 3)


def patterns(size, bound):
    """Enumerate loopless multigraphs with labeled terminal vertices."""
    vertices = list(range(size))
    pairs = list(combinations(vertices, 2))
    for multiplicities in product(range(bound + 1), repeat=len(pairs)):
        edges = [e for e, m in zip(pairs, multiplicities) for _ in range(m)]
        degrees = Counter(v for e in edges for v in e)
        if any(d > bound for d in degrees.values()) or not connected(vertices, edges):
            continue
        available = [v for v in vertices if degrees[v] < bound]
        for terms in powerset(available):
            if terms and len(terms) <= bound:
                yield vertices, edges, sorted(terms)


def local_steps():
    for size in range(1, 5):
        for nodes, edges, terminals in patterns(size, 3):
            for q in range(len(terminals), 4):
                for used in combinations(range(q), len(terminals)):
                    z = -1
                    arms = [size + i for i in range(q)]
                    host = edges + [(a, z) for a in arms]
                    host += [(arms[i], t) for i, t in zip(used, terminals)]
                    degree = Counter(v for e in host for v in e)
                    degree.update(arms)
                    require(all(1 <= d <= 3 for d in degree.values()), "host degree")
                    require(connected(nodes + arms + [z], host), "host disconnected")
                    for take in (True, False):
                        active = {arms[i] for i in used}
                        active.update(nodes if take else [z])
                        trace = [e for e in host if set(e) <= active]
                        require(connected(active, trace), "trace disconnected")
                        require(len(trace) == len(used) + take * len(edges), "unintended contact")
                        require(not any(arms[i] in active for i in set(range(q)) - set(used)),
                                "spare label active")


def prefix(b):
    """Follow persistent edge labels through collar and pattern steps."""
    edges = [(0, 1)] * b
    vertices = [0, 1]
    for take in [True, False, True, False]:
        incident = defaultdict(list)
        for label, (u, v) in enumerate(edges):
            incident[u].append(label)
            incident[v].append(label)
        parent, s, local = {}, {}, []
        for v in vertices:
            q = len(incident[v])
            z = (v, -1)
            parent[z] = v
            for i, e in enumerate(incident[v]):
                a = (v, i)
                parent[a] = v
                s[v, e] = a
                local.append((a, z))
                if take:
                    terminal = (v, q+i)
                    parent[terminal] = v
                    local.append((a, terminal))
                    if i:
                        local.append(((v, q+i-1), terminal))
        old = [(s[u, j], s[v, j]) for j, (u, v) in enumerate(edges)]
        require([(parent[x], parent[y]) for x, y in old] == edges, "edge on wrong pair")
        require(all(parent[x] == parent[y] for x, y in local), "edge crosses parents")
        require(len({v for e in old for v in e}) == 2*len(old), "multiple retained edges")
        vertices = list(parent)
        edges = old + local
        require(connected(vertices, edges), "prefix disconnected")
        degree = Counter(v for e in edges for v in e)
        require(all(1 <= degree[v] <= b for v in vertices), "vertex cut bound")
        if not take:
            require(all(degree[x] + degree[y] - 2 == 2 for x, y in old), "collar cut bound")


if __name__ == "__main__":
    check_cuts()
    local_steps()
    prefix(3)
    prefix(5)
    print("Cut, attachment and persistent edge checks passed.")
