"""Exact bridge profiles, compressed realizations and independent finite checks."""

from collections import Counter
from itertools import combinations_with_replacement, permutations
from math import comb, prod


def balanced(d):
    return bool(d) and min(d) > 0 and sum(d) % 2 == 0 and 2 * max(d) <= sum(d)


def minimum(d):
    """Return the least number of bridges for balanced positive degrees."""
    assert balanced(d)
    leaves = d.count(1)
    peak = max((x for x in d if x >= 2), default=0)
    return max((leaves + 1) // 2, peak + leaves - sum(d) // 2)


def some_bridge(d):
    """Select an odd side excluding a largest entry by suffix subset sums."""
    assert balanced(d)
    top, *tail = sorted(d, reverse=True)
    cap = sum(d) - 2 * top + 1
    reach = {0}
    for x in reversed(tail):
        if x > (cap + 1) // 2:
            break
        if any(x - 1 <= y <= cap - x and (y + x) % 2 for y in reach):
            return True
        reach.update({x + y for y in reach if x + y <= cap})
    return False


def weights(d, labels):
    """List the possible external degrees up to the size of a spanning tree."""
    if not labels:
        return ()
    n = len(d)
    values = [d[i] for i in labels]
    if len(values) == 1:
        return (values[0],) if values[0] < n else ()
    if min(values) < 2:
        return ()
    s = sum(values)
    low = max(s % 2, 2 * max(values) - s)
    return range(low, min(n - 1, s - 2 * len(values)) + 1, 2)


def transforms(polynomials, radices, inverse=False):
    """Subset zeta transform on multiplicity vectors, in place."""
    stride = 1
    for radix in radices:
        for base in range(0, len(polynomials), stride * radix):
            for offset in range(base, base + stride):
                for t in reversed(range(1, radix)):
                    out = polynomials[offset + t * stride]
                    for s in range(t):
                        factor = comb(t, s)
                        if inverse and (t - s) % 2:
                            factor = -factor
                        for term, c in polynomials[offset + s * stride].items():
                            out[term] += factor * c
        stride *= radix


def types(d, labels):
    """Represent a submultiset by the first available labels of each value."""
    groups = {}
    for i in labels:
        groups.setdefault(d[i], []).append(i)
    radices = [len(a) + 1 for a in groups.values()]
    members = []
    for index in range(prod(radices)):
        a = []
        for group in groups.values():
            index, count = divmod(index, len(group) + 1)
            a.extend(group[:count])
        members.append(tuple(a))
    return radices, members


def covers(blocks, size, cap):
    """Sum the ordered cover polynomials truncated by order and weight."""
    power = Counter({(0, 0, 0): 1})
    total = power.copy()
    while power:
        new = Counter()
        for (i, b, p), a in power.items():
            for (j, u, q), c in blocks.items():
                if i + j <= size and b + u <= cap:
                    new[i + j, b + u, p + q] += a * c
        total.update(new)
        power = new
    return total


def profiles(d, labels):
    """For each subset and total weight retain the greatest positive block count."""
    radices, members = types(d, labels)
    options = [weights(d, a) for a in members]
    polynomials = [Counter((len(a), b, int(b > 0)) for b in bs)
                   for a, bs in zip(members, options)]
    transforms(polynomials, radices)
    cap = 2 * (len(d) - 1)
    polys = [covers(poly, len(labels), cap) for poly in polynomials]
    transforms(polys, radices, inverse=True)
    table = []
    for poly, a in zip(polys, members):
        best = {}
        for (size, weight, positive), count in poly.items():
            if size == len(a) and count:
                assert count > 0
                best[weight] = max(best.get(weight, -1), positive)
        table.append(best)
    return members, options, table


def recover(members, options, table, total):
    """Recover a best partition from the table of exact-cover coefficients."""
    index = len(table) - 1
    result = []
    while index:
        current = set(members[index])
        for block in range(1, index + 1):
            if not current.issuperset(members[block]):
                continue
            remainder = index - block
            choice = next((b for b in options[block] if
                           table[remainder].get(total - b, -2) + (b > 0)
                           == table[index][total]), None)
            if choice is not None:
                result.append((tuple(sorted(current.difference(members[remainder]))), choice))
                total -= choice
                index = remainder
                break
        else:
            raise AssertionError("No partition with that weight")
    assert total == 0
    return result


def spectrum(d, lower=0):
    """Return a realizing partition for every attainable count at least lower."""
    assert balanced(d)
    n = len(d)
    assert lower >= 0
    if lower >= n:
        return {}
    order = sorted(range(n), key=d.__getitem__, reverse=True)
    limit = 2 * (n - 1 - lower)
    labels = order[:limit]
    fixed = [((i,), d[i]) for i in order[limit:]]
    demand = sum(b for _, b in fixed)
    if demand > 2 * (n - 1):
        return {}
    members, options, table = profiles(d, labels)
    out = {}
    for w, p in table[-1].items():
        t, odd = divmod(w + demand, 2)
        if not odd and lower <= t < n and t + (t > 0) <= p + len(fixed):
            out[t] = fixed + recover(members, options, table, w)
    return out


def least_plan(d):
    """Separate leaves and collect the other labels in one block."""
    low = [((i,), 1) for i, x in enumerate(d) if x == 1]
    high = tuple(i for i, x in enumerate(d) if x > 1)
    return low + ([(high, 2 * minimum(d) - len(low))] if high else [])


def edge(i, j):
    assert i != j
    return (i, j) if i < j else (j, i)


def robust(values):
    """Realize degrees at least two by a bridgeless connected multigraph."""
    assert min(values.values()) >= 2
    m = sum(values.values()) // 2
    v = sorted(values, key=values.get, reverse=True)
    x, y = v[:2]
    assert values[x] <= m and sum(values.values()) == 2 * m
    if values[x] == m:
        return Counter({edge(x, u): values[u] for u in v[1:]})
    rest = values.copy()
    if values[v[-1]] == 2:
        z = v[-1]
        del rest[z]
        graph = robust(rest)
        a, b = next(iter(graph))
        graph[a, b] -= 1
        if not graph[a, b]:
            del graph[a, b]
        graph[edge(a, z)] += 1
        graph[edge(b, z)] += 1
        return graph
    t = min(values[y] - 2, m - values[v[2]])
    assert t > 0
    rest[x] -= t
    rest[y] -= t
    graph = robust(rest)
    graph[edge(x, y)] += t
    return graph


def build(d, plan):
    """Lift a forest by spending the outstanding degrees of its blocks."""
    assert sorted(i for a, _ in plan for i in a) == list(range(len(d)))
    graph = Counter()
    ends = []
    for a, b in plan:
        assert b in weights(d, a)
        if len(a) == 1:
            ends.append([a[0]] * b)
            continue
        e = (sum(d[i] for i in a) - b) // 2
        values = {}
        remaining = 2 * e - 2 * len(a)
        for i in a:
            change = min(remaining, min(e, d[i]) - 2)
            values[i] = 2 + change
            remaining -= change
        assert remaining == 0
        graph.update(robust(values))
        ends.append([i for i in a for _ in range(d[i] - values[i])])
    while any(ends):
        leaf = next(i for i, a in enumerate(ends) if len(a) == 1)
        partner = max((i for i in range(len(ends)) if i != leaf),
                      key=lambda i: len(ends[i]))
        graph[edge(ends[leaf].pop(), ends[partner].pop())] += 1
    return graph


def inspect(d, graph):
    """Test each single edge by deleting it and checking endpoint reachability."""
    n = len(d)
    deg = [0] * n
    adj = [set() for _ in d]
    for (x, y), weight in graph.items():
        assert 0 <= x < y < n and weight > 0
        deg[x] += weight
        deg[y] += weight
        adj[x].add(y)
        adj[y].add(x)
    assert deg == list(d)

    def component(x):
        seen = {x}
        stack = [x]
        while stack:
            for v in adj[stack.pop()] - seen:
                seen.add(v)
                stack.append(v)
        return seen

    count = 0
    for (x, y), weight in graph.items():
        if weight == 1:
            adj[x].remove(y)
            adj[y].remove(x)
            count += y not in component(x)
            adj[x].add(y)
            adj[y].add(x)
    return count, len(component(0)) == n


def realizations(d):
    """Enumerate each symmetric multiplicity matrix with zero diagonal."""
    n = len(d)
    remaining = list(d)
    graph = {}

    def extend(i, j):
        while i < n and not remaining[i]:
            i, j = i + 1, i + 2
        if i == n:
            yield dict(graph)
            return
        if j == n or sum(remaining[j:]) < remaining[i]:
            return
        for t in range(min(remaining[i], remaining[j]) + 1):
            if t:
                graph[i, j] = t
            remaining[i] -= t
            remaining[j] -= t
            yield from extend(i, j + 1)
            remaining[i] += t
            remaining[j] += t
            if t:
                del graph[i, j]

    yield from extend(0, 1)


def check_degrees(d):
    direct = {inspect(d, g) for g in realizations(d)}
    counts = {t for t, _ in direct}
    assert bool(counts) == balanced(d)
    if not counts:
        return
    plans = spectrum(d)
    assert counts == set(plans), (d, counts, plans)
    assert minimum(d) == min(counts)
    assert some_bridge(d) == (max(counts) > 0)
    assert inspect(d, build(d, least_plan(d)))[0] == min(counts)
    for t, plan in plans.items():
        assert inspect(d, build(d, plan))[0] == t
    for lower in range(len(d)):
        result = spectrum(d, lower)
        assert set(result) == {t for t in counts if t >= lower}
        for t, plan in result.items():
            assert inspect(d, build(d, plan))[0] == t
    m = sum(d) // 2
    if m <= len(d) - 1:
        assert max(counts) == m
    if m >= len(d) - 1:
        connected = [t for t, c in direct if c]
        assert min(connected) == (m if m == len(d) - 1 else d.count(1))
        assert max(connected) == max(counts)
        if max(counts) > 0:
            assert (max(counts), False) not in direct


def encoded(xs, ys, zs):
    """Numerical Matching with Target Sums encoded by separated degrees."""
    k = len(xs)
    assert len(ys) == len(zs) == k and len(set(xs + ys + zs)) == 3 * k
    assert min(xs + ys + zs) > 0 and sum(xs) + sum(ys) == sum(zs)
    factor = 10 * (3 * k + 1)
    return ([k] + [factor * (4 * x + 1) for x in xs]
            + [factor * (4 * y + 3) for y in ys]
            + [factor * (4 * z + 4) + 1 for z in zs])


def check_matching(xs, ys, zs):
    possible = any(sorted(x + y for x, y in zip(xs, perm)) == sorted(zs)
                   for perm in permutations(ys))
    d = encoded(xs, ys, zs)
    assert balanced(d)
    k = len(xs)
    result = spectrum(d, k)
    assert set(result) == ({k} if possible else set())
    for t, plan in result.items():
        assert inspect(d, build(d, plan)) == (t, True)


def check_partition(values):
    assert sum(values) % 2 == 0
    k = sum(values) // 2
    d = [2 * k + 1] * 2 + [2 * x for x in values]
    expected = any(sum(x for i, x in enumerate(values) if mask >> i & 1) == k
                   for mask in range(1 << len(values)))
    assert some_bridge(d) == expected
    result = spectrum(d)
    assert set(result) == ({0, 1} if expected else {0})
    for t, plan in result.items():
        assert inspect(d, build(d, plan))[0] == t


def check():
    for n in range(1, 7):
        for d in combinations_with_replacement(range(1, 5), n):
            check_degrees(d)
    assert set(spectrum([1, 1, 2, 2])) == {1, 3}
    for values in ([1, 1], [2, 4], [1, 2, 3], [2, 2, 2], [2, 3, 7, 8], [3, 4, 6, 9]):
        check_partition(values)
    for triples in (([1, 3], [10, 15], [11, 18]), ([1, 3], [10, 15], [12, 17]),
                    ([1, 3, 5], [10, 15, 22], [11, 18, 27]),
                    ([1, 3, 5], [10, 15, 22], [12, 17, 27])):
        check_matching(*triples)
    huge = 10 ** 240
    for d in ([huge, huge, 2], [huge - 2, huge, 4, 2, 2],
              [1, 1, 1, huge - 1, huge], [huge] * 5 + [huge + 2],
              [huge, huge // 2, huge // 2, 1, 1]):
        assert balanced(d)
        result = spectrum(d)
        assert min(result) == minimum(d)
        for t, plan in result.items():
            assert inspect(d, build(d, plan))[0] == t
    print("Bridge counts, constructions, cut tests and numerical reductions passed.")


if __name__ == "__main__":
    check()
