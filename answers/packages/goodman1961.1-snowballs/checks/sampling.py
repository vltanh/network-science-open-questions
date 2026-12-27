"""Replay Goodman's sample from the interviewed rows and seed labels."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


@dataclass(frozen=True)
class Estimate:
    seeded: int
    observed: int
    covered: int
    estimate: Fraction
    residual_variance_estimate: Fraction
    saved_variance_estimate: Fraction


def _reach(rows, seeds, s):
    seen = set(seeds)
    edge = set(seeds)
    for _ in range(s):
        if not edge:
            break
        if not edge <= rows.keys():
            raise ValueError("A required interview row is missing.")
        edge = {y for x in edge for y in rows[x]} - seen
        seen.update(edge)
    return seen


def _closed_components(rows):
    """Iterative Kosaraju search with an outgoing boundary test."""
    reverse = {x: [] for x in rows}
    for x, row in rows.items():
        for y in row:
            if y in rows:
                reverse[y].append(x)
    visited = set()
    order = []
    for root in rows:
        if root in visited:
            continue
        visited.add(root)
        stack = [(root, iter(rows[root]))]
        while stack:
            x, adjacent = stack[-1]
            for y in adjacent:
                if y in rows and y not in visited:
                    visited.add(y)
                    stack.append((y, iter(rows[y])))
                    break
            else:
                order.append(x)
                stack.pop()
    while order:
        root = order.pop()
        if root not in visited:
            continue
        visited.remove(root)
        members = {root}
        frontier = [root]
        while frontier:
            x = frontier.pop()
            for y in reverse[x]:
                if y in visited:
                    members.add(y)
                    visited.remove(y)
                    frontier.append(y)
        if all(y in members for x in members for y in rows[x]):
            yield members


def _validate(rows, s, k, p):
    p = Fraction(p)
    if s < 1 or k < 1 or not 0 < p < 1:
        raise ValueError("Require positive s and k and probability strictly between zero and one.")
    rows = {x: tuple(row) for x, row in rows.items()}
    if any(x in row or len(set(row)) != k or len(row) != k for x, row in rows.items()):
        raise ValueError("Each interview must name k distinct other people.")
    return rows, p


def replay(rows, seeds, s, k, p):
    """Use only outgoing nominations through stage s, inclusive.

    Labels are hashable. The mapping has one row per interview, containing
    k distinct labels other than the respondent. Boundary names need no rows.
    Supply p as a Fraction to specify a rational probability exactly.
    """
    rows, p = _validate(rows, s, k, p)
    seeds = set(seeds)
    if _reach(rows, seeds, s) != rows.keys():
        raise ValueError("The interview file does not match the seed set and horizon.")
    groups = [c for c in _closed_components(rows) if len(c) == s+k]
    left = seeds.copy()
    for c in groups:
        left.difference_update(c)
    reached = _reach(rows, left, s)
    z = sum(c <= reached for c in groups)
    h = len(groups)-z
    b = (1-p)**(s+k)
    a = 1-b
    return Estimate(sum(not seeds.isdisjoint(c) for c in groups), len(groups), z,
                    z+h/a, b*h/a**2, b*z/a)


def history_mean(rows, s, k, p):
    """Average over all possible histories from an unmarked interview file.

    This enumerates subsets of interviewees outside the completed groups.
    The running time can be exponential in the file size.
    """
    rows, p = _validate(rows, s, k, p)
    groups = [c for c in _closed_components(rows) if len(c) == s+k]
    others = set(rows).difference(*groups)
    q = 1-p
    b = q**(s+k)
    a = 1-b
    total = weighted = Fraction()
    for size in range(len(others)+1):
        for seeds in combinations(others, size):
            try:
                reached = _reach(rows, seeds, s)
            except ValueError:
                continue
            if others <= reached <= rows.keys():
                z = sum(c <= reached for c in groups)
                mass = p**size*q**(len(others)-size)*a**(len(groups)-z)
                total += mass
                weighted += mass*z
    if not total:
        raise ValueError("There is no seed set compatible with the interviews.")
    return (len(groups)-b*weighted/total)/a
