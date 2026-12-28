"""Input recurrences from Janson, Knuth, Łuczak and Pittel, Sections 5 and 7."""

from fractions import Fraction as Q


def coupled(first, second, current):
    """Multiply the preceding row operators to eliminate the auxiliary row."""
    def equation(r, d):
        a, b = current(r, d)
        c, e = second(r-1, d)
        f, g = first(r-1, d)
        h, i = first(r-1, d-1)
        return {(0, 0): a, (0, 1): b, (1, 0): -c*f,
                (1, 1): -c*g-e*h, (1, 2): -e*i}
    return equation


plain = coupled(
    lambda r, d: (3*r+Q(1, 2)-d, 2*r+1-d),
    lambda r, d: (3*r+Q(5, 2)-d, 2*r+2-d),
    lambda r, d: (6*r-2*d, 0),
)

primed = coupled(
    lambda r, d: (3*r+Q(1, 2)-d, -(3*r+Q(3, 2)-d)),
    lambda r, d: (3*r+Q(5, 2)-d, -(3*r+Q(7, 2)-d)),
    lambda r, d: (6*r-2*d, -2*(2*r+1-d)),
)
