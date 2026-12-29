"""Finite checks for the programs and the cubic tree of decagons."""
from itertools import product


def tree_masks(rank):
    """Test the bound a = 2 on the free tree with the basis generators."""
    degree = 2 * rank
    for bits in product(range(2), repeat=degree + 1):
        center, *neighbors = bits
        score = center * (sum(neighbors) - 2)
        # In a child the central bit and the bit toward its parent are fixed.
        costs = [adjacent * (center - 2) for adjacent in neighbors]
        assert score + sum(costs) <= 0
        for slot, parent in enumerate(neighbors):
            potential = center * (parent - 2)
            assert score + sum(costs) - costs[slot] <= potential
            if not any(bits):
                assert potential == 0


def phase_cycle(tags, n):
    """Use B = {0,1} on the integer line and a single orbit of tags.

    A tag consists of a label at position 1 and the directions of the
    labels 0 and 1. Position 0 has label 0. Only the labels witnessed by
    the shared vertex have a required orientation across a step.
    """
    size = len(tags)
    if any((arrows[label] == 1) == (tags[(x+1) % size][1][0] == -1)
           for x, (label, arrows) in enumerate(tags)):
        return
    states = tuple(product(range(size), product(range(n), repeat=2)))

    def step(state, way):
        x, phases = state
        k = x if way == 1 else (x-1) % size
        label, arrows = tags[k]
        result = [0, 0]
        for i in range(2):
            j = i ^ label
            shift = -1 if arrows[i] == 1 else 1
            if way == 1:
                result[j] = (phases[i] + shift) % n
            else:
                result[i] = (phases[j] - shift) % n
        return (x+way) % size, tuple(result)

    def anchor(state, pos, label):
        for _ in range(state[1][label]):
            way = tags[state[0]][1][label]
            if not way:
                break
            src = state[0] if way == 1 else (state[0]-1) % size
            label ^= tags[src][0]
            pos += way
            state = step(state, way)
        return pos, label

    misses = 0
    for u in states:
        v = step(u, 1)
        assert step(v, -1) == u
        label, arrows = tags[u[0]]
        # Inverse label transport sends the home label 0 at position 1
        # to the label seen for that position in the central bag.
        home = (anchor(u, 0, 0), 0)
        neighbor = (anchor(v, 1, 0), 0 ^ label)
        if label:
            assert home != neighbor
        elif home != neighbor:
            source = u if arrows[label] == 1 else v
            assert source[1][0] == 0
            misses += 1
    assert n * misses <= len(states)


def decagons():
    forward = [6, 11, 16, 0, 4, 7, 11, 15, 18, 22]
    shares = [1, 0, 0, 1, 1, 2, 1, 1, 2, 1]
    ports = [{2*i, (2*i+3) % 10} for i in range(5)]
    for pair in ports:
        assert sum(shares[j] for j in pair) == 2
    for j in range(10):
        assert forward[j] + 22 - forward[j-1] + shares[j] == (
            7 if j in ports[0] else 27)
    for bits in range(1, 1 << 10):
        piece = {j for j in range(10) if (bits >> j) & 1}
        m = len(piece)
        edges = sum((j+1) % 10 in piece for j in piece)
        full = sum(port <= piece for port in ports)
        if full:
            assert 22*edges + 2*full + 40 <= 27*m
        for parent in ports:
            for incoming in range(1 + len(parent & piece)):
                matched = full - (parent <= piece) + (incoming == 2)
                assert 22*(edges+incoming) + 2*matched <= 27*m + 4*(incoming == 2)
                assert edges + incoming <= m + m//4

    # Pack the pieces of a partition of the full decagon.
    best = [0]
    for j in range(1, 11):
        best.append(max(best[j-m] + 2*(m + m//4) for m in range(1, j+1)))
    assert best[-1] == 24
    for radius in range(8):
        inner = 1 + sum(5 * 4**k for k in range(radius))
        leaves = 5 * 4**radius
        assert 10*inner + 4*leaves == 22*inner + 8
        assert 10*inner + 2*(inner-1) + 5*leaves == 27*inner + 8


def line_states(n):
    def step(state, i):
        previous, phase = state
        return 1-previous, (phase + (1 if i != previous else -1)) % n

    total = 0
    for state in product(range(2), range(n)):
        total += 20
        for i in range(2):
            other = step(state, i)
            assert step(other, i) == state
            predecessor = state if state[0] == i else other
            if predecessor[1]:
                total += 2
    assert total == 48*n - 8


if __name__ == "__main__":
    for rank in range(1, 5):
        tree_masks(rank)
    alphabet = tuple(product(range(2), product(range(-1, 2), repeat=2)))
    for length in range(1, 4):
        for word in product(alphabet, repeat=length):
            for period in (2, 3, 4):
                phase_cycle(word, period)
    decagons()
    for period in range(1, 20):
        line_states(period)
    print("Tree potentials, phase matching, decagon prices and line cuts passed.")
