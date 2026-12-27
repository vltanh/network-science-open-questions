"""Balanced partitions and representatives for exceptional vertices."""

from collections import Counter


def dimensions(w, labels):
    if len(labels) != len(w) or not labels:
        raise ValueError("Give a label for each vertex of a nonempty graph")
    counts = Counter(labels)
    if any(type(i) is not int for i in labels) or set(counts) != set(range(len(counts))):
        raise ValueError("Labels must be consecutive integers starting at zero")
    if len(set(counts.values())) != 1:
        raise ValueError("All blocks must have the same size")
    return len(counts), counts[0]


def cut(w, labels):
    """Ordered external cost. Divide by two for the usual undirected cut."""
    return sum(w[u][v] for u, a in enumerate(labels) for v, b in enumerate(labels) if a != b)


def groups(d, k, n):
    """Restricted growth strings for feasible unlabeled groupings."""
    stack = [()]
    while stack:
        current = stack.pop()
        if len(current) == d:
            yield current
            continue
        counts = Counter(current)
        for i in reversed(range(min(k, len(counts) + 1))):
            if counts[i] < n:
                stack.append(current + (i,))


def residual_fees(w, ordinary, twice_offset, exceptional, k, n):
    members = [[e for e, label in exceptional.items() if label == i] for i in range(k)]
    return {v: [-(n - len(row)) * twice_offset[v] - 2 * sum(w[v][e] for e in row)
                for row in members] for v in ordinary}


def result(w, start, labels):
    moved = [v for v, (i, j) in enumerate(zip(start, labels)) if i != j]
    return {"labels": list(labels), "ordered_cut": cut(w, labels),
            "ordered_gain": cut(w, start) - cut(w, labels), "moved": moved,
            "blocks": sorted({start[v] for v in moved})}
