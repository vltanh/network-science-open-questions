"""Enumerate small hosts and verify the communication cost and cut bounds."""

from itertools import combinations, product
from random import Random


def prufer(n, word):
    degree = [1]*n
    for x in word:
        degree[x] += 1
    for x in word:
        y = next(i for i, val in enumerate(degree) if val == 1)
        yield x, y
        degree[y] -= 1
        degree[x] -= 1
    yield tuple(i for i, val in enumerate(degree) if val)


def read(n, edges):
    adj = [[] for _ in range(n)]
    for x, y in edges:
        length = 1 + int((x < 3) == (y < 3))
        adj[x].append((y, length))
        adj[y].append((x, length))
    parent = [-1] * n
    label = [-1] * n
    parent[0] = label[0] = 0
    order = [0]
    for i in order:
        for j, _ in adj[i]:
            if parent[j] < 0:
                parent[j] = i
                label[j] = j if j < 3 else label[i]
                order.append(j)
    if len(order) != n:
        return None
    assert sum(map(len, adj)) == 2*(n-1)
    charge = [0]*n
    for i in (1, 2):
        if parent[i] >= 3:
            charge[parent[i]] += 1
    assert sum(charge) <= 2
    dist = []
    for s in range(n):
        row = [-1]*n
        row[s] = 0
        order = [s]
        for i in order:
            for j, d in adj[i]:
                if row[j] == -1:
                    order.append(j)
                    row[j] = row[i]+d
        dist.append(row)
    for x in range(3, n):
        for i in range(3):
            assert dist[x][i]+2*charge[x] >= 1+2*(label[x] != i)
        for y in range(3, x):
            assert dist[x][y]+2*(charge[x]+charge[y]) >= 2+2*(label[x] != label[y])
    return label, dist


def assignment(size, graph, r, bits):
    requests = {}
    copies = []
    tree = [(i, 3) for i in range(3)]
    n = 4

    def add(i, j, w):
        pair = tuple(sorted((i, j)))
        requests[pair] = requests.get(pair, 0) + w

    for _ in range(r):
        layer = list(range(n, n+size))
        copies.append(layer)
        n += size
        for a, i in enumerate(layer):
            tree.append((i, bits[a]))
        for edge in graph:
            for a, b in (edge, edge[::-1]):
                u, v = layer[a], layer[b]
                x, y = n, n+1
                n += 2
                for j in (0, 1):
                    add(u, j, 1)
                    add(v, j, 1)
                for i, j in ((x, 0), (x, 2), (y, 1), (y, 2)):
                    add(i, j, 2)
                for i, j in ((u, x), (x, y), (y, v)):
                    add(i, j, 1)
                left, right = (0, 1) if bits[a] == 0 and bits[b] == 1 else (2, 2)
                tree.extend([(x, left), (y, right)])
    return n, requests, copies, tree


def cut(bits, graph):
    return sum(bits[x] != bits[y] for x, y in graph)


def costs(n, requests, dist):
    main = sum(w*dist[i][j] for (i, j), w in requests.items())
    extra = sum(dist[i][j] for i, j in combinations(range(n), 2) if (i, j) not in requests)
    return main, 2*n*n*main + extra


def check(graph, r, data, trace):
    n, req, copies, _ = data
    label, dist = trace
    main, full = costs(n, req, dist)
    best = max(cut([label[i] == 1 for i in layer], graph) for layer in copies)
    delta = max(sum(i in e for e in graph) for i in range(len(copies[0])))
    assert main+2*r*best+24*delta >= 68*r*len(graph)
    return full


def exhaustive():
    for n in range(4, 7):
        for word in product(range(n), repeat=n-2):
            assert read(n, prufer(n, word))
    graph = [(0, 1)]
    data = assignment(2, graph, 1, (0, 1))
    n = data[0]
    opt = 10**9
    count = 0
    edges = product(range(3), range(3, n))
    for tree in combinations(edges, n-1):
        trace = read(n, tree)
        if trace is not None:
            count += 1
            opt = min(opt, check(graph, 1, data, trace))
    assert count == 3**(n-4)*(n-3)**2
    assert opt < 66*2*n*n


def larger():
    rng = Random(116)
    for k in (2, 3, 4):
        graph = list(combinations(range(k), 2))
        for r in (1, 2):
            for bits in product(range(2), repeat=k):
                data = assignment(k, graph, r, bits)
                n, req, _, tree = data
                label, dist = read(n, tree)
                main, full = costs(n, req, dist)
                assert main == 68*r*len(graph)-2*r*cut(bits, graph)
                assert 0 < full-2*n*n*main < 2*n*n
                if k == 4:
                    assert set(req.values()) == {1, 2, 6}
            for _ in range(120):
                check(graph, r, data, read(n, prufer(n, rng.choices(range(n), k=n-2))))


if __name__ == "__main__":
    exhaustive()
    larger()
    print("Terminal decoding, canonical costs and cut inequalities passed.")
