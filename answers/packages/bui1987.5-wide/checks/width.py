"""Finite checks for the flow, separation and balance arguments. Standard library only."""
from collections import Counter, deque
from itertools import combinations
from math import comb, factorial
from random import Random


def submasks(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s-1) & mask


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def regular(residual):
    if not any(residual):
        yield ()
        return
    i = next(j for j, k in enumerate(residual) if k)
    for neighbors in combinations([j for j in range(i+1, len(residual)) if residual[j]], residual[i]):
        rem = list(residual)
        rem[i] = 0
        for j in neighbors:
            rem[j] -= 1
        for later in regular(rem):
            yield tuple((i, j) for j in neighbors)+later


def cost(E, X):
    return sum(((X >> u) ^ (X >> v)) & 1 for u, v in E)


def transfer():
    """Simple graph masses for the complete list of cubic graphs on eight labels."""
    d, n = 3, 4
    splits = [s for s in range(1 << (2*n)) if (s & 1) and s.bit_count() == n]
    totals, unique, multiple, planted = (Counter() for _ in range(4))
    for G in regular([d]*(2*n)):
        counts = Counter(cost(G, A) for A in splits)
        b = min(counts)
        totals[b] += 1
        if counts[b] == 1:
            unique[b] += 1
        else:
            multiple[b] += 1
        planted.update(counts)
    assert sum(totals.values()) == 19355
    for b in totals:
        m = n*d-b
        pairings = factorial(m)//(2**(m//2)*factorial(m//2))
        all_mass = comb(2*n, n)*comb(n*d, b)**2*factorial(b)*pairings**2
        factor = 2*factorial(d)**(2*n)
        assert planted[b]*factor <= all_mass
        assert unique[b]+multiple[b] == totals[b]
        assert unique[b]+2*multiple[b] <= planted[b]
    assert unique[0] and sum(multiple.values())


def flow(N, E, Y):
    """Integral minimum of 4 cut(Z) + |Y xor Z| by augmenting paths."""
    s, t = N, N+1
    cap = [[0]*(N+2) for _ in range(N+2)]
    for u, v in E:
        cap[u][v] += 4
        cap[v][u] += 4
    for i in range(N):
        if (Y >> i) & 1:
            cap[s][i] += 1
        else:
            cap[i][t] += 1
    value = 0
    while True:
        parent = {s: None}
        q = deque([s])
        while q:
            u = q.popleft()
            for v, c in enumerate(cap[u]):
                if c and v not in parent:
                    parent[v] = u
                    q.append(v)
        if t not in parent:
            Z = sum(1 << u for u in parent if u < N)
            assert value == 4*cost(E, Z)+(Y ^ Z).bit_count()
            return Z, value
        v = t
        while v != s:
            u = parent[v]
            cap[u][v] -= 1
            cap[v][u] += 1
            v = u
        value += 1


def components(adj, P):
    while P:
        C = P & -P
        while True:
            new = C
            for i in bits(C):
                new |= P & adj[i]
            if new == C:
                break
            C = new
        P ^= C
        yield C


def optimize(E, Y, blocks):
    """Compute the cheapest cut for each attainable final size."""
    table = {Y.bit_count(): cost(E, Y)}
    for B in blocks:
        options = {}
        for X in submasks(B):
            k = (X & ~Y).bit_count()-(X & Y).bit_count()
            options[k] = min(options.get(k, 10**6), cost(E, Y ^ X)-cost(E, Y))
        next_table = {}
        for m, c in table.items():
            for k, delta in options.items():
                next_table[m+k] = min(next_table.get(m+k, 10**6), c+delta)
        table = next_table
    return table


def run(N, d, E, seed, rng):
    U = (1 << N)-1
    adj = [0]*N
    for i, j in E:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    assert all(x.bit_count() == d for x in adj)
    scores = [cost(E, X) for X in range(1 << N)]
    A = min((x for x in range(1 << N) if x.bit_count() == N//2), key=scores.__getitem__)
    b = scores[A]
    Y = seed
    travel = 0
    while True:
        Z, val = flow(N, E, Y)
        assert val == min(4*c+(Y ^ X).bit_count() for X, c in enumerate(scores))
        if val == 4*scores[Y]:
            break
        travel += (Y ^ Z).bit_count()
        Y = Z
    assert travel+4*scores[Y] <= 4*scores[seed]
    if (A ^ Y).bit_count() > N//2:
        A ^= U
    D = A ^ Y
    for C in components(adj, D):
        gain = scores[Y]-scores[Y ^ C]
        assert 4*gain <= C.bit_count()
        assert gain == sum(1-2*cost([(i, j)], A) for i, j in E
                           if cost([(i, j)], C))
    for _ in range(8):
        F = rng.getrandbits(N)
        X = D & ~F
        T = 0
        for C in components(adj, F):
            if any(adj[i] & C for i in bits(X)):
                T |= C
        allowed = U & ~F
        for i in bits(T | X):
            allowed &= ~adj[i]
        red = X | (allowed & rng.getrandbits(N))
        limit = (X | T).bit_count()
        blocks = []
        for B in components(adj, F | red):
            if B.bit_count() <= limit:
                blocks.append(B)
            else:
                assert not (B & X)
                blocks.extend(components(adj, F & B))
        assert optimize(E, Y, blocks)[N//2] == b
        local = optimize(E, Y, list(components(adj, F)))
        assert min(c+d*abs(k-N//2) for k, c in local.items()) <= b+2*d*X.bit_count()


def examples():
    rng = Random(198705)
    for n, d in [(5, 3), (6, 3), (6, 4), (7, 3)]:
        for k in range(3):
            E = set()
            for j in range(2):
                labels = list(range(n*j, n*(j+1)))
                rng.shuffle(labels)
                for i in range(n):
                    for t in range(1, d//2+1):
                        E.add(tuple(sorted((labels[i], labels[(i+t) % n]))))
                if d % 2:
                    for i in range(n//2):
                        E.add(tuple(sorted((labels[i], labels[i+n//2]))))
                if n*d % 2:
                    if not j:
                        dangling = labels[-1]
                    else:
                        E.add((dangling, labels[-1]))
            left = next(e for e in sorted(E) if max(e) < n)
            right = next(e for e in sorted(E) if min(e) >= n)
            E.difference_update([left, right])
            pairs = list(zip(left, right))
            if any(e in E for e in pairs):
                pairs = list(zip(left, right[::-1]))
            E.update(pairs)
            seed = ((1 << n)-1) ^ (1 << k) ^ (1 << (n+k))
            run(2*n, d, sorted(E), seed, rng)


if __name__ == "__main__":
    transfer()
    examples()
    print("Width counts, terminal cuts, error identities and component repair passed.")
