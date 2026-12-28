"""Exercise the merge algorithm on reproducible random dendrograms."""

from argparse import ArgumentParser
from random import Random
from factors import curve, pairs


def random_merges(n, rng):
    active = list(range(n))
    for parent in range(n, 2*n - 1):
        i = rng.randrange(len(active))
        active[i], active[-1] = active[-1], active[i]
        u = active.pop()
        j = rng.randrange(len(active))
        v = active[j]
        active[j] = parent
        yield u, v


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("leaves", type=int, nargs="?", default=100000)
    n = parser.parse_args().leaves
    if n < 2:
        parser.error("provide at least two leaves")
    rng = Random(144)
    previous = 0
    for k, hit in curve(n, random_merges(n, rng), random_merges(n, rng)):
        assert previous <= hit.common <= hit.profile <= min(hit.left, hit.right)
        assert 3 * hit.common <= hit.scaled
        previous = hit.common
    assert k == 1 and hit.common == pairs(n)
    print("Large merge sequence passed.")
