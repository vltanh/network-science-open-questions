"""Finite cut, level phase, residual and vote checks for sampled terminal flows."""
from collections import Counter, deque
from itertools import combinations
from random import Random


def adjacency(n, E):
    g = [set() for _ in range(n)]
    for u, v in E:
        assert u != v and v not in g[u]
        g[u].add(v)
        g[v].add(u)
    return g


def crossing(E, S):
    return {(u, v) for u, v in E if (u in S) != (v in S)}


def distance(g, root):
    dist = [len(g)+1]*len(g)
    dist[root] = 0
    q = deque([root])
    while q:
        i = q.popleft()
        for j in g[i]:
            if dist[j] > dist[i]+1:
                dist[j] = dist[i]+1
                q.append(j)
    return dist


def terminals(g, s, t, radius):
    """Simultaneous balls, with ties assigned to the first seed."""
    a, b = distance(g, s), distance(g, t)
    S = {i for i in range(len(g)) if a[i] <= radius and a[i] <= b[i]}
    T = {i for i in range(len(g)) if b[i] <= radius and b[i] < a[i]}
    assert s in S and t in T and not (S & T)
    return S, T


def solve(N, E, S, T):
    """Contract both terminals, keeping each undirected residual pair distinct."""
    s, t = N, N+1
    vtx = [s if i in S else t if i in T else i for i in range(N)]
    g = [[] for _ in range(N+2)]
    arcs = []
    for u, v in E:
        i, j = vtx[u], vtx[v]
        if i == j:
            continue
        g[i].append(len(arcs))
        arcs.append([j, 1])
        g[j].append(len(arcs))
        arcs.append([i, 1])
    value = 0
    phases = []
    while True:
        dist = [N+3]*(N+2)
        dist[s] = 0
        q = deque([s])
        while q:
            i = q.popleft()
            for e in g[i]:
                j, rem = arcs[e]
                if rem and dist[i]+1 < dist[j]:
                    dist[j] = dist[i]+1
                    q.append(j)
        if dist[t] == N+3:
            side = {i for i in range(N) if dist[vtx[i]] < N+3}
            C = crossing(E, side)
            assert value == len(C) and S <= side and T.isdisjoint(side)
            return C, phases
        assert not phases or phases[-1] < dist[t]
        phases.append(dist[t])
        index = [0]*(N+2)

        def augment(i):
            if i == t:
                return True
            while index[i] < len(g[i]):
                e = g[i][index[i]]
                j, rem = arcs[e]
                if rem and dist[j] == dist[i]+1 and augment(j):
                    arcs[e][1] -= 1
                    arcs[e ^ 1][1] += 1
                    assert arcs[e][1]+arcs[e ^ 1][1] == 2
                    return True
                index[i] += 1
            return False

        while augment(s):
            value += 1


def exhaustive():
    """Check all terminal pairs and radii through diameter on switched cliques."""
    for n in (4, 5):
        L = list(range(n))
        V = set(range(2*n))
        E = set(combinations(L, 2)) | set(combinations(range(n, 2*n), 2))
        E.difference_update([(0, 1), (n, n+1)])
        E.update([(0, n), (1, n+1)])
        g = adjacency(2*n, E)
        for s, t in combinations(range(2*n), 2):
            for R in range(4):
                S, T = terminals(g, s, t, R)
                ans, phases = solve(2*n, E, S, T)
                free = V-S-T
                exact = min(len(crossing(E, S | set(y))) for k in range(len(free)+1)
                            for y in combinations(free, k))
                assert exact == len(ans) and phases


def margins():
    """Enumerate signs on small boundaries to test the residual inequality."""
    for length in range(1, 8):
        for forward in range(length+1):
            for backward in range(length+1-forward):
                net = forward-backward
                open_edges = length-forward
                assert length-net <= 2*open_edges
                assert length-abs(net) <= 2*open_edges


def planted(n, d, b, rng):
    """Rejection on simplicity of each internal completion, then sparse deletion."""
    E = set()
    stubs = []
    for side in (0, 1):
        while True:
            pool = list(range(side*n, (side+1)*n))*d
            rng.shuffle(pool)
            edges = [tuple(sorted(pair)) for pair in zip(pool[::2], pool[1::2])]
            used = [v for pair in edges[:b//2] for v in pair]
            if len(set(used)) < b or len(set(edges)) < len(edges):
                continue
            if any(u == v for u, v in edges):
                continue
            E.update(edges[b//2:])
            stubs.append(used)
            break
    rng.shuffle(stubs[1])
    E.update(zip(*stubs))
    return E


def trials():
    rng = Random(198701)
    for n, d, b, radius in [(500, 3, 2, 3), (800, 4, 4, 2), (1500, 5, 6, 2)]:
        E = planted(n, d, b, rng)
        g = adjacency(2*n, E)
        assert all(len(row) == d for row in g)
        A = set(range(n))
        target = crossing(E, A)
        assert len(target) == b
        # A deliberately imperfect balanced estimate controls the stopping time.
        estimate = (A-{0, 1}) | {n, n+1}
        r = (d+1)//2
        votes = Counter()
        lengths = []
        separated = 0
        j = 0
        while j < r or separated < 4*j:
            j += 1
            for _ in range(12):
                s, t = rng.sample(range(2*n), 2)
                separated += (s in estimate) != (t in estimate)
                S, T = terminals(g, s, t, radius)
                C, phases = solve(2*n, E, S, T)
                lengths.append(len(phases))
                votes.update(C)
        B = {e for e, v in votes.items() if v >= 3*j}
        assert B == target
        print("half-size", n, "degree", d, "cut", b, "maximum phases", max(lengths))


if __name__ == "__main__":
    exhaustive()
    margins()
    trials()
    print("Terminal cuts, residual bounds, phase lengths and votes passed.")
