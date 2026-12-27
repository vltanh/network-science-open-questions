"""Check a price certificate without running the optimizer."""

import json
from pathlib import Path
import sys

from hierarchy import Hierarchy, validate
from partition import cut, dimensions, result


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integers(row, length):
    require(type(row) is list and len(row) == length and all(type(x) is int for x in row),
            "Malformed integer vector")


def check_cover(patterns, d, k, n):
    """Every legal next label must occur at every proper prefix."""
    prefixes = {pattern[:j] for pattern in patterns for j in range(d + 1)}
    require(() in prefixes, "Missing empty prefix")
    for prefix in prefixes:
        if len(prefix) == d:
            continue
        limit = min(k - 1, max(prefix, default=-1) + 1)
        for i in range(limit + 1):
            if prefix.count(i) < n:
                require(prefix + (i,) in prefixes, "Missing feasible grouping")


def check(w, start, proof):
    validate(w)
    k, n = dimensions(w, start)
    domain = set(range(len(w)))
    exceptional = proof["exceptional"]
    integers(exceptional, len(exceptional))
    require(exceptional == sorted(set(exceptional)) and set(exceptional) <= domain,
            "Invalid exceptional set")
    ordinary = tuple(sorted(domain.difference(exceptional)))
    integers(proof["offsets_doubled"], len(ordinary))
    offsets = dict(zip(ordinary, proof["offsets_doubled"]))
    coefficients = {}
    for row, coefficient in proof["clusters"]:
        integers(row, len(row))
        group = frozenset(row)
        require(type(coefficient) is int and row == sorted(group) and group not in coefficients,
                "Malformed cluster")
        coefficients[group] = coefficient
    Hierarchy(ordinary, offsets, coefficients).check(w)

    best = proof["optimum"]["labels"]
    require(dimensions(w, best) == (k, n), "Infeasible optimum")
    require(result(w, start, best) == proof["optimum"], "Inconsistent optimum statistics")
    target = cut(w, best)
    patterns = set()
    for placement in proof["placements"]:
        row, labels = placement["pattern"], placement["labels"]
        integers(row, len(exceptional))
        require(dimensions(w, labels) == (k, n), "Infeasible placement")
        require([labels[e] for e in exceptional] == row, "Incorrect placement")
        require(tuple(row) not in patterns, "Duplicate placement")
        require(all(i <= 1 + max(row[:j], default=-1) for j, i in enumerate(row)),
                "Noncanonical grouping")
        patterns.add(tuple(row))
        require(target <= cut(w, labels), "A placement beats the proposed optimum")
        pi, tau = placement["pi"], placement["tau"]
        integers(pi, k)
        require(len(tau) == len(coefficients), "Missing cluster prices")
        for (group, c), prices in zip(coefficients.items(), tau):
            integers(prices, k)
            for i, t in enumerate(prices):
                x = sum(labels[v] == i for v in group)
                require(abs(t - 2*c*x) <= c, "A marginal price is out of bounds")
        for v in ordinary:
            # Direct sum over the exceptional neighbours assigned to each block.
            def price(i):
                assigned = [e for e in exceptional if labels[e] == i]
                arcs = sum(ts[i] for group, ts in zip(coefficients, tau) if v in group)
                return (arcs - pi[i] - (n - len(assigned))*offsets[v]
                        - 2*sum(w[v][e] for e in assigned))

            require(price(labels[v]) == min(map(price, range(k))), "A cheaper adjusted label exists")
    check_cover(patterns, len(exceptional), k, n)
    return target


if __name__ == "__main__":
    source = json.loads(Path(sys.argv[1]).read_text())
    print(check(source["weights"], source["labels"], json.load(sys.stdin)))
