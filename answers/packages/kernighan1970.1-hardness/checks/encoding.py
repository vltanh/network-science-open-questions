"""Construct the finite instances using unordered edges and zero-based labels."""

from itertools import combinations


def cut(edges, labels):
    """Undirected units. The draft's C is twice this number."""
    return sum(labels[u] != labels[v] for u, v in edges)


def board(n, h, k, graph):
    """The first k*n vertices are movers. Anchors follow in label order."""
    assert 2 <= h <= n and k >= 2
    graph = set(graph)
    assert all(0 <= u < v < n for u, v in graph)
    edges = set(graph)
    x = [i for i in range(k) for _ in range(n)]
    x.extend(i for i in range(k) for _ in range(15*n))
    deg = [0]*n
    for u, v in graph:
        deg[u] += 1
        deg[v] += 1

    def hub(i):
        return k*n + 15*n*i

    for i in range(k):
        edges.update(combinations(range(hub(i), hub(i)+15*n), 2))
        for v in range(n):
            u = i*n + v
            home, dest = hub(i), hub((i+1) % k)
            c = n+2
            forward = c+deg[v]+1-h if i == 0 else (c+(u == n) if v < h else 0)
            edges.update((u, home+t) for t in range(c))
            edges.update((u, dest+t) for t in range(forward))
    return edges, tuple(x), (n, hub(1), hub(0))


def route(n, h, k, x, chosen):
    y = list(x)
    for i in range(k):
        for v in chosen if i == 0 else range(h):
            y[i*n+v] = (i+1) % k
    return tuple(y)


def contacts(m, edges, triangle):
    """Represent the permutation as destinations in group-major order."""
    d = m + 1
    pi = list(range(m*d))
    for u, v in edges:
        pi[u*d+v], pi[v*d+u] = v*d+u, u*d+v
    for u, v in zip(triangle, triangle[1:]+triangle[:1]):
        pi[u*d+m] = v*d+m
    return pi


def grid(m, d, pi):
    """Generate the cubic graph, with horizontal and vertical sites interleaved."""
    assert sorted(pi) == list(range(m*d))
    width = 10*(d+1)
    size = 2*width**2

    def site(u, i, j, vertical=0):
        return size*u + 2*(i*width+j) + vertical

    for u in range(m):
        for i in range(width):
            for j in range(width):
                a = site(u, i, j)
                yield a, site(u, i, (j+1) % width)
                yield a+1, site(u, (i+1) % width, j, 1)
                if i == j and i < d:
                    v, p = divmod(pi[u*d+i], d)
                    yield a, site(v, p, p, 1)
                else:
                    yield a, a+1


def first_graph(clauses):
    """A literal is (variable, satisfying bit). Use only prefix consistency."""
    positions = []
    for i, clause in enumerate(clauses):
        prefix = []
        for v, b in clause:
            requirements = set(prefix + [(v, b)])
            positions.append((i, requirements))
            prefix.append((v, 1-b))
    graph = set()
    for u, v in combinations(range(len(positions)), 2):
        i, a = positions[u]
        j, b = positions[v]
        if i != j and len({var for var, _ in a | b}) == len(a | b):
            graph.add((u, v))
    return graph
