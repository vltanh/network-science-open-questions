"""Exact balanced cut optimization by deletion to four-point costs."""

import argparse
from collections import Counter
import json
import sys

from flow import Assignment, cluster_order
from hierarchy import find_deletion
from partition import cut, dimensions, groups, residual_fees, result


def solve(w, start, limit=None):
    k, n = dimensions(w, start)
    found = find_deletion(w, limit)
    if found is None:
        return None
    deleted, tree = found
    order = cluster_order(tree)
    answer = {"exceptional": list(deleted),
              "offsets_doubled": [tree.twice_offset[v] for v in tree.vertices],
              "clusters": [[sorted(s), tree.coefficient[s]] for s in order],
              "placements": []}
    best = list(start)
    score = cut(w, best)
    for pattern in groups(len(deleted), k, n):
        extra = dict(zip(deleted, pattern))
        used = Counter(pattern)
        capacity = [i for i in range(k) for _ in range(n - used[i])]
        p = dict(zip(tree.vertices, capacity, strict=True))
        fees = residual_fees(w, tree.vertices, tree.twice_offset, extra, k, n)
        assignment, pi, tau = Assignment(tree, fees, k).solve(p)
        full = assignment | extra
        labels = [full[v] for v in range(len(w))]
        answer["placements"].append({"pattern": list(pattern), "labels": labels,
                                     "pi": pi, "tau": tau})
        candidate = cut(w, labels)
        if candidate < score:
            score, best = candidate, labels
    answer["optimum"] = result(w, start, best)
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, help="maximum permitted deletion size")
    parser.add_argument("--short", action="store_true", help="use the single-exception radius")
    args = parser.parse_args()
    data = json.load(sys.stdin)
    w, start = data["weights"], data["labels"]
    if args.short:
        from trade import improve
        answer = improve(w, start)
    else:
        answer = solve(w, start, args.limit)
    if answer is None:
        raise SystemExit("No four-point deletion set within the requested limit")
    print(json.dumps(answer, sort_keys=True))


if __name__ == "__main__":
    main()
