"""Exact finite checks for sphere observations, walks and hidden matchings."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


class Graph:
    def __init__(self, n=0, edges=()):
        self.adj = [set() for _ in range(n)]
        for u, v in edges:
            self.link(u, v)

    def node(self):
        self.adj.append(set())
        return len(self.adj) - 1

    def link(self, u, v):
        assert u != v and v not in self.adj[u]
        self.adj[u].add(v)
        self.adj[v].add(u)

    def cut(self, u, v):
        self.adj[u].remove(v)
        self.adj[v].remove(u)

    def edges(self):
        return [(u, v) for u, ns in enumerate(self.adj) for v in sorted(ns) if u < v]

    def ball(self, x, limit=None, omit=None):
        dist = {x: 0}
        queue = deque([x])
        while queue:
            u = queue.popleft()
            if dist[u] == limit:
                continue
            for v in self.adj[u]:
                if v not in dist and (u, v) != omit:
                    dist[v] = dist[u] + 1
                    queue.append(v)
        return dist

    def walks(self, start, length):
        visited = set()
        counts = [0] * (length + 1)

        def visit(u, n):
            counts[n] += 1
            if n < length:
                visited.add(u)
                for v in self.adj[u] - visited:
                    visit(v, n + 1)
                visited.remove(u)
        visit(start, 0)
        return counts

    def short_edges(self, g):
        return [(u, v) for u, v in self.edges() if v in self.ball(u, g-2, (u, v))]


def small_cell(graph, x, kind):
    a, b, c, d, e, f, g = (graph.node() for _ in range(7))
    for pair in [(x, a), (a, b), (a, c), (b, d), (b, e), (c, f), (c, g)]:
        graph.link(*pair)
    cycle = [d, e, f, g] if kind else [d, f, e, g]
    for u, v in zip(cycle, cycle[1:] + cycle[:1]):
        graph.link(u, v)


def radius_law(graph, start, gate):
    """Counts by number of open bonds give a polynomial for all p."""
    edges = graph.edges()
    dist = graph.ball(start)
    laws = Counter()
    for b in range(1 << len(edges)):
        wet = Graph(len(graph.adj), (e for i, e in enumerate(edges) if b >> i & 1)).ball(start)
        laws[b.bit_count(), max(dist[v] for v in wet), gate in wet] += 1
    return laws


def inspect_small_cells():
    cells = [Graph(1), Graph(1)]
    for kind, cell in enumerate(cells):
        small_cell(cell, 0, kind)
        assert cell.walks(0, 5) == [1, 1, 2, 4, 8, 16 - 4*kind]
    assert radius_law(cells[0], 0, 0) == radius_law(cells[1], 0, 0)

    # Leaf 6 shares its left parent with 7 and its right parent with 8.
    common = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5),
              (2, 6), (2, 7), (3, 8), (4, 6), (4, 8), (5, 7)]
    left, right = (Graph(9, common + [(6, v)]) for v in [7, 8])
    for x in [0, 1]:
        one = radius_law(left, x, 1-x)
        two = radius_law(right, x, 1-x)
        for j in range(13):
            for r in range(3):
                assert sum(one[j, r, k] for k in [0, 1]) == sum(two[j, r, k] for k in [0, 1])
            assert sum(one[j, r, True] for r in range(3)) == sum(two[j, r, True] for r in range(3))
    assert left.walks(0, 4) != right.walks(0, 4)


def binary(graph, x, depth):
    level = [x]
    for j in range(depth):
        children = []
        for u in level:
            for _ in range(1 if not j else 2):
                v = graph.node()
                graph.link(u, v)
                children.append(v)
        level = children
    return level


def complete(graph, left, right, gap):
    """Fill free degree slots. For one set of leaves use left == right."""
    one_side = left == right
    stubs = [u for u in left for _ in range(3-len(graph.adj[u]))]
    other = stubs if one_side else [u for u in right for _ in range(3-len(graph.adj[u]))]
    chosen = set()
    while stubs:
        x = stubs.pop()
        close = graph.ball(x, gap-2)
        good = next((i for i in range(len(other)-1, -1, -1) if other[i] not in close), None)
        if good is not None:
            y = other.pop(good)
            chosen.add((x, y))
            graph.link(x, y)
            continue
        y = other.pop()
        blocked = set(close) | set(graph.ball(y, gap-2))
        u, v = min((u, v) for u, v in chosen if u not in blocked and v not in blocked)
        graph.cut(u, v)
        chosen.remove((u, v))
        graph.link(x, v)
        graph.link(u, y)
        chosen.update([(x, v), (u, y)])
    assert not other
    return sorted(chosen)


def build_pendant(a, depth, kind):
    graph = Graph(1)
    leaves = binary(graph, 0, depth)
    if kind:
        graph.link(leaves[0], leaves[1 << (a-1)])
    complete(graph, leaves, leaves, 2*a+2)
    assert all(len(ns) == 3 for ns in graph.adj[1:])
    assert len(graph.short_edges(2*a+2)) == kind*(2*a+1)
    return graph


def two_ports(a, depth):
    graph = Graph(4, [(0, 1), (0, 2), (1, 3)])
    gap = 2*a + 4
    for side in [0, 1]:
        x, y = (2, 3) if not side else (3, 2)
        left = binary(graph, x, depth-2)
        right = binary(graph, y, depth-2)
        edges = complete(graph, left, right, gap + 2*a)
        leaves = []
        for u, v in edges:
            z = graph.node()
            leaves.append(z)
            graph.cut(u, v)
            graph.link(u, z)
            graph.link(z, v)
        if not side:
            graph.link(leaves[0], leaves[1 << (a-1)])
        complete(graph, leaves, leaves, gap)
    assert all(len(ns) == 3 for ns in graph.adj[2:])
    assert len(graph.short_edges(gap)) == 2*a+1
    return graph


def inspect_girth():
    for a, depth in [(1, 7), (2, 11)]:
        n = depth+a+1
        for b in [0, 1]:
            counts = build_pendant(a, depth, b).walks(0, n)
            expected = [1] + [1 << j for j in range(n)]
            expected[n] -= 2*b
            assert counts == expected
        cell = two_ports(a, depth)
        x, y = cell.walks(0, n), cell.walks(1, n)
        assert x[:n] == y[:n] and y[n] - x[n] == 2


def inspect_shells():
    for period in range(2, 9):
        radius = period//2
        first = {}
        for s in product([0, 1], repeat=period):
            # Boundary nodes of the two components after deleting the starting edge.
            boundary = [(0, False), (-1, True)]
            counts = [s[0]]
            for k in range(1, radius+1):
                children = []
                count = 0
                for h, up in boundary:
                    if up:
                        count += s[h % period]
                        children.append((h-1, True))
                    for _ in range(1 if up else 2):
                        count += s[(h+1) % period]
                        children.append((h+1, False))
                boundary = children
                formula = ((1 << k)*s[k % period] + s[-k % period] +
                           sum((1 << (k-1-j))*s[(k-1-2*j) % period] for j in range(k)))
                assert count == formula
                counts.append(count)
            assert tuple(counts) not in first
            first[tuple(counts)] = s
        s = [1] + [0]*(period-1)
        t = s.copy()
        t[radius] = 1
        assert all(s[i] == t[i] for i in range(1-radius, radius))


def absent(switch, i=0):
    a, b, c, d = range(4*i, 4*i+4)
    return {(a, c), (b, d)} if switch else {(a, b), (c, d)}


def marked_block(m, bits, mark=True):
    holes = set().union(*(absent(f, i) for i, f in enumerate(bits)))
    # For the cubic example the common edge 03 passes through the connector.
    if m == 4:
        holes.add((0, 3))
    graph = Graph(m, set(combinations(range(m), 2)) - holes)
    if m == 4:
        joint = graph.node()
        graph.link(0, joint)
        graph.link(3, joint)
    for x in range(len(bits)*4):
        small_cell(graph, x, mark and x % 4 == 0)
    assert max(map(len, graph.adj)) <= m-1
    return [graph.walks(4*i+1, 6) for i in range(len(bits))]


def inspect_markers():
    for m, b in [(4, 1), (5, 1), (9, 2)]:
        plain = marked_block(m, [0]*b, mark=False)
        for bits in product([0, 1], repeat=b):
            counts = marked_block(m, bits)
            for i, bit in enumerate(bits):
                assert plain[i][:6] == counts[i][:6]
                assert plain[i][6]-counts[i][6] == 4*(b-1+bit)


def exact_law(m, edges, num, den):
    """Invert the events that the observed set is contained in a fixed set."""
    # All masses have denominator den^|edges|.
    law = []
    for s in range(1 << m):
        inside = sum(bool((s >> u & 1) and (s >> v & 1)) for u, v in edges)
        law.append(den**inside * (den-num)**(len(edges)-inside))
    for x in range(m):
        for s in range(1 << m):
            if s >> x & 1:
                law[s] -= law[s ^ (1 << x)]
    assert min(law) >= 0 and sum(law) == den**len(edges)
    return law


def observed_moments(m, edges, num, den):
    law = exact_law(m, edges, num, den)
    assert all(isinstance(n, int) for n in law)
    total = sum(law)
    q = Fraction(den-num, den)
    marginal = [Fraction(sum(w for s, w in enumerate(law) if not s >> x & 1), total)
                for x in range(m)]
    for x, y in combinations(range(m), 2):
        joint = Fraction(sum(w for s, w in enumerate(law)
                             if not s & ((1 << x) | (1 << y))), total)
        assert marginal[x]*marginal[y]/joint == q**int((x, y) in edges)
        if den == 2*(m-1) and num == 1:
            assert (joint-marginal[x]*marginal[y] > Fraction(1, 16*(m-1))) == ((x, y) in edges)


def inspect_samples():
    for m in [4, 5, 8]:
        edges = set(combinations(range(m), 2)) - absent(0)
        observed_moments(m, edges, 1, 2*(m-1))
        observed_moments(m, edges, 3, 5)
        if m <= 5:
            direct = Counter()
            for assignment in product([0, 1], repeat=len(edges)):
                mask = 0
                for (x, y), flag in zip(edges, assignment):
                    if flag:
                        mask |= (1 << x) | (1 << y)
                direct[mask] += 1
            assert exact_law(m, edges, 1, 2) == [direct[s] for s in range(1 << m)]
    for num, den in [(1, 64), (1, 8), (1, 2), (7, 8)]:
        fixed = set(combinations(range(8), 2))
        laws = [exact_law(8, fixed - absent(a) - absent(b, 1), num, den)
                for a, b in [(0, 0), (1, 0), (0, 1)]]
        for i in range(2):
            for s in range(256):
                side = (s >> (4*i)) & 15
                if side not in {3, 12, 5, 10}:
                    assert laws[i+1][s] == laws[0][s]
        assert any(a == 0 < b for a, b in zip(*laws[:2]))
        # Exchangeability cancels the leading product of signed changes.
        for r in range(9):
            def direction(t):
                return int(t in (3, 12))-int(t in (5, 10))
            assert sum(direction(s & 15)*direction(s >> 4)
                       for s in range(256) if s.bit_count() == r) == 0


def inspect_conditioning():
    # Count open subsets of a clique with no isolated vertex and mark the
    # first edge, or that edge and an independent edge, as required open.
    for r in range(4, 49):
        for denominator in [2, r, r*r]:
            qnum = denominator-1
            ways = []
            for required in [0, 1, 2]:
                mass = 0
                for j in range(r-2*required+1):
                    free = comb(r-j, 2)-required
                    closed = comb(r, 2)-comb(r-j, 2)
                    mass += ((-1)**j * comb(r-2*required, j)
                             * denominator**free * qnum**closed)
                ways.append(mass)
            p = Fraction(1, denominator)
            alpha = Fraction(ways[1], ways[0])
            beta = Fraction(ways[2], ways[1])
            assert p <= alpha <= p + Fraction(2, r-1)
            assert p <= beta <= p + Fraction(2, r-3)


def panel_checks():
    # Figure 5 of Aliste-Prieto, Crew, Spirkl and Zamora, in its original labelling.
    base = {(1, 2), (2, 3), (3, 4), (4, 5), (4, 8), (5, 8),
            (6, 7), (2, 6), (3, 6), (3, 7), (5, 7)}
    panels = [base | {(1, v), (4, v)} for v in [7, 6]]
    image = [0, 7, 5, 4, 6, 2, 8, 3, 1]
    for flag in [0, 1]:
        f = (lambda v: 6 if v == 7 else v) if flag else image.__getitem__
        g = f if flag else (lambda v: v)
        def pairs(panel, project):
            return Counter(tuple(sorted((project(i), project(j))))
                           for i, j in panel - {(6, 7)})
        assert pairs(panels[0], f) == pairs(panels[1], g)

    def signature(panel):
        edges = sorted(panel)
        hist = Counter()
        for mask in range(1 << len(edges)):
            cc = list(range(9))
            for i, (u, v) in enumerate(edges):
                if mask >> i & 1:
                    cc = [cc[u] if x == cc[v] else x for x in cc]
            sizes = tuple(sorted(Counter(cc[1:]).values()))
            hist[mask.bit_count(), sizes] += 1
        return hist

    def words(panel):
        table = Counter()
        for h in range(1, 9):
            for w in permutations(range(1, 9), h):
                e = sum((min(i, j), max(i, j)) in panel for i, j in zip(w, w[1:]))
                for runs in range(h-e, h+1):
                    table[h, runs] += comb(e, h-runs)
        return table

    assert signature(panels[0]) == signature(panels[1])
    small, large = map(words, panels)
    assert not (small-large)
    assert large-small == {(7, 1): 8, (7, 2): 16, (8, 1): 10, (8, 2): 40, (8, 3): 48}
    assert [small[h, 1] for h in range(1, 9)] == [8, 26, 66, 134, 210, 236, 192, 76]


if __name__ == "__main__":
    inspect_small_cells()
    inspect_girth()
    inspect_shells()
    inspect_markers()
    inspect_samples()
    inspect_conditioning()
    panel_checks()
    print("Sphere laws, cycle lengths, walk counts, decoding, path packings and active sets verified.")
