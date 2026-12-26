"""Generate and recognize Luce structures using hearts with truncated lengths."""

from itertools import combinations_with_replacement, permutations, product


def distances(rows):
    """All shortest positive walk lengths, by a search from each source."""
    answer = []
    for root in range(len(rows)):
        levels = [None] * len(rows)
        todo = [(root, 0)]
        for v, d in todo:
            for u in rows[v]:
                if levels[u] is None:
                    levels[u] = d + 1
                    todo.append((u, d + 1))
        if None in levels:
            raise ValueError("The digraph must be strongly connected.")
        answer.append(levels)
    return answer


def positive_diameter(rows):
    return max(map(max, distances(rows)))


def graph(m, edges):
    rows = [set() for _ in range(m)]
    for u, v in edges:
        if u == v or v in rows[u]:
            raise ValueError("An expansion must be simple and loopless.")
        rows[u].add(v)
    return rows


def expand(k, links):
    """Branch labels are 0 to k-1. Each triple is (tail, head, length)."""
    edges = []
    m = k
    for x, y, w in links:
        if w < 1:
            raise ValueError("Link lengths must be positive.")
        for _ in range(w - 1):
            edges.append((x, m))
            x = m
            m += 1
        edges.append((x, y))
    return graph(m, edges)


def compress(rows):
    """Extract the heart. For a single cycle return (0, ())."""
    incoming = [0] * len(rows)
    for row in rows:
        for u in row:
            incoming[u] += 1
    branches = [u for u, row in enumerate(rows) if len(row) != 1 or incoming[u] != 1]
    index = {u: i for i, u in enumerate(branches)}
    links = []
    for x in branches:
        for y in rows[x]:
            length = 1
            while y not in index:
                y, = rows[y]
                length += 1
            links.append((index[x], index[y], length))
    return len(branches), tuple(sorted(links))


def legal(links):
    direct = [(x, y) for x, y, w in links if w == 1]
    return (all(w > 0 for _, _, w in links) and all(x != y for x, y in direct)
            and len(direct) == len(set(direct)))


def metric(k, links):
    """Exact positive diameter on the expansion from weighted branch distances."""
    inf = float("inf")
    d = [[0 if i == j else inf for j in range(k)] for i in range(k)]
    for x, y, w in links:
        d[x][y] = min(d[x][y], w)
    for t, i, j in product(range(k), repeat=3):
        d[i][j] = min(d[i][j], d[i][t] + d[t][j])
    best = max(map(max, d))
    for v in range(k):
        best = max(best, min(w + d[y][v] for x, y, w in links if x == v))
    for i, (x, y, w) in enumerate(links):
        if w == 1:
            continue
        best = max(best, w + d[y][x])
        for v in range(k):
            best = max(best, w - 1 + d[y][v], d[v][x] + w - 1)
        for j, (u, _, z) in enumerate(links):
            if i != j and z > 1:
                best = max(best, w + z - 2 + d[y][u])
    return best


def truncate(k, links, s=None, *, exact=False):
    """At order m, ask for diameter at most (or exactly) m-s."""
    if s is None:
        s = len(links) - k
    if s < 0:
        raise ValueError("Use a nonnegative saving.")
    cutoff = max(2, s + 1 + int(exact))
    return tuple((x, y, min(w, cutoff)) for x, y, w in links)


def qualifies(k, links, s=None, *, exact=False):
    """The heart is assumed strongly connected and of positive excess."""
    r = len(links) - k
    if s is None:
        s = r
    clipped = truncate(k, links, s, exact=exact)
    if not legal(clipped):
        return False
    saving = sum(w for _, _, w in clipped) - r - metric(k, clipped)
    return saving == s if exact else saving >= s


def canonical(k, links):
    """Small instances use all branch permutations. Sorting allows parallel links."""
    images = (tuple(sorted((p[x], p[y], *data) for x, y, *data in links))
              for p in permutations(range(k)))
    return min(images, key=lambda image: (tuple(t[:2] for t in image), image))


def hearts(r):
    """Representatives of the reduced, strongly connected hearts of excess r."""
    for k in range(1, 2 * r + 1):
        for pairs in combinations_with_replacement(product(range(k), repeat=2), k + r):
            indeg, outdeg = [0] * k, [0] * k
            for x, y in pairs:
                outdeg[x] += 1
                indeg[y] += 1
            if (min(indeg) == 0 or min(outdeg) == 0 or
                    any(indeg[i] + outdeg[i] < 3 for i in range(k))):
                continue
            if canonical(k, pairs) != pairs:
                continue
            rows = [set() for _ in range(k)]
            for x, y in pairs:
                rows[x].add(y)
            try:
                distances(rows)
            except ValueError:
                continue
            yield k, pairs


def templates(r, s=None, *, exact=False):
    """Accepted capped hearts. A maximal symbol permits independent stretching."""
    if s is None:
        s = r
    cutoff = max(2, s + 1 + int(exact))
    for k, pairs in hearts(r):
        for weight in product(range(1, cutoff + 1), repeat=len(pairs)):
            links = tuple((x, y, w) for (x, y), w in zip(pairs, weight, strict=True))
            if canonical(k, links) == links and qualifies(k, links, s, exact=exact):
                yield k, links


def stretch(links, cutoff, surplus):
    if not links:
        if surplus == 0:
            yield ()
        return
    x, y, w = links[0]
    for t in range(surplus + 1 if w == cutoff else 1):
        for rest in stretch(links[1:], cutoff, surplus - t):
            yield ((x, y, w + t),) + rest


def representatives(m, n, p=None, *, exact=False):
    """One adjacency list per isomorphism class, for small positive excess."""
    if not 2 <= n <= m:
        raise ValueError("Use 2 ≤ n ≤ m.")
    if p is None:
        p = 2 * m - n
    if p < m or p > m * (m - 1):
        return
    r, s = p - m, m - n
    if r == 0:
        if m == n:
            yield graph(m, ((i, (i + 1) % m) for i in range(m)))
        return
    seen = set()
    cutoff = max(2, s + 1 + int(exact))
    for k, links in templates(r, s, exact=exact):
        extra = p - sum(w for _, _, w in links)
        if extra < 0:
            continue
        for expanded in stretch(links, cutoff, extra):
            key = canonical(k, expanded)
            if key not in seen:
                seen.add(key)
                yield expand(k, key)


def minimum(m, n):
    """First viable excess, with direct formulas at the boundary."""
    if not 2 <= n <= m:
        raise ValueError("Use 2 ≤ n ≤ m.")
    s = m - n
    if s <= 2 or n <= 3:
        return m + s
    for r in range(2, s):
        for _, links in templates(r, s):
            extra = m + r - sum(w for _, _, w in links)
            if extra == 0 or (extra > 0 and any(w == s + 1 for _, _, w in links)):
                return m + r
    return m + s


def large_cutoff_example(r, long):
    """Choose long=r+1 or long=r at the same total length."""
    c = 2 * r + 1 - long
    if r == 1:
        return 2, ((0, 1, long), (0, 1, 2), (1, 0, c))
    if r == 2:
        return 2, ((0, 1, 2), (0, 1, long), (1, 0, c), (1, 0, 1))
    links = [(i, i + 1, 1) for i in range(r)]
    links += [(0, r, long), (r, 0, c), (r, 0, 1)]
    links += [(i + 1, i, 1) for i in range(1, r - 1)]
    return r + 1, tuple(links)


def long_example(r, a):
    return 2, ((0, 1, a),) * (r + 1) + ((1, 0, a),)


def failures(r, lengths):
    """A family of failures for s ≥ 2, with 2r+1 free lengths for r ≥ 2."""
    k = 2 * r
    pairs = [(i, i + 1) for i in range(k - 1)] + [(k - 2, 0), (k - 1, 1)]
    links = [(u, v, w) for (u, v), w in zip(pairs, lengths, strict=True)]
    links.append((k - 1, 0, 1))
    links += [(i + 1, i, 1) for i in range(2, k - 2, 2)]
    return k, tuple(links)
