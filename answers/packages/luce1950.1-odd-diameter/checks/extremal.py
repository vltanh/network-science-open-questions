"""Minimum-size simple digraphs for a positive or ordinary diameter budget."""

from argparse import ArgumentParser
from itertools import permutations


def flower(private):
    """The entries of private count vertices other than the common center."""
    rows = [set()]
    for count in private:
        if count < 1:
            raise ValueError("A petal needs at least one private vertex")
        u = 0
        for _ in range(count):
            v = len(rows)
            rows.append(set())
            rows[u].add(v)
            u = v
        rows[u].add(0)
    return tuple(tuple(sorted(row)) for row in rows)


def triangle(private):
    """Subdivide the arcs in lexicographic order of their two endpoints."""
    rows = [set() for _ in range(3)]
    for (u, v), count in zip(permutations(range(3), 2), private, strict=True):
        if count < 0:
            raise ValueError("An arc cannot have a negative number of subdivisions")
        for _ in range(count):
            z = len(rows)
            rows.append(set())
            rows[u].add(z)
            u = z
        rows[u].add(v)
    return tuple(tuple(sorted(row)) for row in rows)


def optimizer(m, n, *, ordinary=False):
    """Return outgoing neighbor lists indexed by the vertices 0 through m-1."""
    if not 2 <= n <= m:
        raise ValueError("Expected 2 <= n <= m")
    if n == m or (ordinary and n == m - 1):
        return flower([m - 1])
    if n % 6 == 1 and m == 2*n + 1:
        return triangle([(n - 1) // 3] * 6)
    k = n // 2
    large = n - k
    q, a = divmod(m - 1 - large, k)
    return flower([large] + [k] * q + ([a] if a else []))


def minimum(m, n, *, ordinary=False):
    if not 2 <= n <= m:
        raise ValueError("Expected 2 <= n <= m")
    if n == m or (ordinary and n == m - 1):
        return m
    if n % 2 == 0:
        return m + (m - 2) // (n // 2)
    return m + (m - 3) // (n // 2) - int(n % 6 == 1 and m == 2*n + 1)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, help="number of vertices")
    parser.add_argument("n", type=int, help="maximum length of a required walk")
    parser.add_argument("--ordinary", action="store_true", help="allow empty returns")
    args = vars(parser.parse_args())
    rows = optimizer(**args)
    print("Minimum number of arcs", minimum(**args))
    for i, row in enumerate(rows):
        print(i, "->", *row)
