"""Enumeration up to colour-preserving isomorphism on a single degree fibre.

The iterator streams on discovery. The FIFO delay schedule in the paper
uses a separate clock. This implementation memoizes transition requests.
"""

from dataclasses import dataclass
from itertools import combinations

from actions import Action, after, align, inverse, marks, orbit, sift
from degree import feasible, minus, plus


@dataclass
class Profile:
    degrees: tuple
    prefix: tuple
    order: tuple
    step: tuple | None = None


def profiles(pairs, initial, connected):
    """Strip demand on a pair at a time, keeping a short ordered interface."""
    prefix = pairs.zero
    order = ()
    d = tuple(initial)
    n = len(d)
    while True:
        active = [i for i in pairs.v if d[i]]
        m = sum(d) // 2
        if max(d) == m:
            yield Profile(d, prefix, order)
            return
        active.sort(key=lambda i: d[i] == initial[i])
        tree = connected and m == len(active) - 1
        if tree:
            i = next(i for i in active if d[i] == 1)
            j = next(j for j in active if d[j] > 1)
            size = 1
        else:
            i, j = next((a, b) for a, b in combinations(active, 2)
                        if not connected or max(d[a], d[b]) > 1)
            bounds = [d[i], d[j]] + [m - d[v] for v in active if v not in (i, j)]
            if connected:
                bounds.append(m - len(active) + 1)
            size = max(1, min(bounds) // (n * n))
        yield Profile(d, prefix, order, (i, j, size))
        prefix = pairs.edit(prefix, [], [(i, j)], size)
        order += tuple(v for v in (i, j) if v not in order)
        d = tuple(w - size if v in (i, j) else w for v, w in enumerate(d))
        assert feasible(d, connected)
        assert sum(0 < a < b for a, b in zip(d, initial)) <= 2


def drive(job):
    """Resolve calls to lower profiles with an explicit continuation stack."""
    jobs = [job]
    result = None
    while jobs:
        try:
            child = jobs[-1].send(result)
        except StopIteration as done:
            jobs.pop()
            result = done.value
        else:
            jobs.append(child)
            result = None
    return result


class Table:
    def __init__(self, pairs, colours, prof, connected, lower):
        self.p = pairs
        self.colours = colours
        self.prof = prof
        self.types = tuple(zip(colours, prof.degrees))
        self.connected = connected
        self.lower = lower
        self.reps = []
        self.group = []
        self.by_key = {}
        self.steps = {}
        self.boundary = tuple(i for i in prof.order if prof.degrees[i])
        self.finished = frozenset(i for i in pairs.v if not prof.degrees[i])
        if lower is None:
            self.star()
        else:
            self.build()

    def star(self):
        d = self.prof.degrees
        hub = d.index(max(d))
        self.reps.append(tuple(d[b] if a == hub else d[a] if b == hub else 0
                               for a, b in self.p.pairs))
        self.group.append(tuple(tuple(j if v == i else i if v == j else v
                                      for v in self.p.v)
                                for i, j in self.p.pairs if self.types[i] == self.types[j]))

    def build(self):
        """Apply inverse edits and classify with the table below."""
        i, j, size = self.prof.step
        types = self.lower.types
        for x in self.lower.reps:
            seen = set()
            for u, v in marks(types, [types[i], types[j]]):
                shift = align(types, types, [(u, i), (v, j)])
                y = self.p.move(shift, x)
                for z in self.p.lifts(y, i, j, size, self.connected):
                    if z in seen or (self.connected and not self.p.connected(z)):
                        continue
                    seen.add(z)
                    key, psi, group = drive(self.identify(z, True))
                    if key not in self.by_key:
                        self.by_key[key] = (len(self.reps), psi)
                        self.reps.append(z)
                        self.group.append(group)

    def identify(self, x, generators):
        """Minimize a lower class and the orbit of its signed edit."""
        i, j, size = self.prof.step
        best = None
        actions = []
        for a, b in marks(self.types, [self.types[i], self.types[j]]):
            shift = align(self.types, self.types, [(a, i), (b, j)])
            for y in self.p.reductions(x, a, b, size):
                for z in self.p.repaired(y, self.connected):
                    index, sigma = yield self.lower.lookup(self.p.move(shift, z))
                    tr = after(sigma, shift)
                    tag = self.p.move(tr, minus(x, z))
                    value, rho, stab = orbit(self.p.v, self.lower.group[index], tag,
                                             self.p.move, generators)
                    key = (index, value)
                    if best is None or key < best:
                        best = key
                        ref = after(rho, tr)
                        back = inverse(ref)
                        actions = [after(back, after(g, ref)) for g in stab]
                    elif generators and key == best:
                        actions.append(after(back, after(rho, tr)))
        assert best is not None
        return best, ref, sift(actions)

    def lookup(self, x):
        """Identify x by following a packet path starting at representative zero."""
        tr = self.p.v
        index = 0
        for y in self.p.path(self.reps[0], x, self.connected):
            z = self.p.move(tr, y)
            step = (index, z)
            if step not in self.steps:
                key, psi, _ = yield self.identify(z, False)
                target, ref = self.by_key[key]
                self.steps[step] = (target, after(inverse(ref), psi))
            index, tau = self.steps[step]
            tr = after(tau, tr)
        assert self.p.move(tr, x) == self.reps[index]
        return index, tr

    def parses(self, graph):
        """Yield a residual and the locations of its ordered marked vertices."""
        p = self.p
        A, F = self.boundary, self.finished
        prefix = self.prof.prefix
        pattern = tuple(w if a in F and b in F else 0
                        for (a, b), w in zip(p.pairs, prefix))
        chunks = p.parts(pattern, F)
        colours = self.colours

        def tags(x, subset):
            return tuple((c, tuple(x[p.idx[v, j]] for j in subset if j != v))
                         for v, c in enumerate(colours))

        template = tags(prefix, A)
        for B in marks(colours, [colours[a] for a in A]):
            sub = tuple(w if a not in B and b not in B else 0
                        for (a, b), w in zip(p.pairs, graph))
            tests = p.component_test(pattern, sub, self.prof.order, template, tags(graph, B))
            parts = p.parts(sub, set(p.v) - set(B))
            used = set()
            for chunk in chunks:
                found = next((part for part in parts if tests(chunk, part)), None)
                if found is None:
                    break
                used |= found
                parts.remove(found)
            else:
                residual = [0 if v in used or w in used else z
                            for (v, w), z in zip(p.pairs, graph)]
                for (a, b), (i, j) in zip(combinations(A, 2), combinations(B, 2)):
                    residual[p.idx[i, j]] -= prefix[p.idx[a, b]]
                if min(residual, default=0) < 0:
                    continue
                residual = tuple(residual)
                if self.connected and not p.connected(residual):
                    continue
                types = tuple(zip(colours, p.deg(residual)))
                shift = align(types, self.types, zip(B, A))
                if shift is not None:
                    yield p.move(shift, residual)

    def key(self, graph):
        """Minimize over parses, including the position of the interface."""
        for y in self.parses(graph):
            index, tr = drive(self.lookup(y))
            placement = after(tr, self.boundary)
            least, _, _ = orbit(self.p.v, self.group[index], placement, after)
            yield index, least

    def outputs(self):
        tags = [self.types[v] for v in self.boundary]
        emitted = set()
        for x in self.reps:
            for locations in marks(self.types, tags):
                perm = align(self.types, self.types, zip(locations, self.boundary))
                graph = plus(self.prof.prefix, self.p.move(perm, x))
                prior = self.lower
                while prior is not None:
                    if next(prior.parses(graph), None) is not None:
                        break
                    prior = prior.lower
                else:
                    key = min(self.key(graph))
                    if key not in emitted:
                        emitted.add(key)
                        yield graph


def tables(degrees, connected=False, species=None):
    d = tuple(degrees)
    if not d or min(d) <= 0:
        raise ValueError("Use a nonempty sequence of positive degrees.")
    colours = tuple(zip(d, (0,) * len(d) if species is None else species, strict=True))
    if not feasible(d, connected):
        return
    pairs = Action(len(d))
    lower = None
    for stage in reversed(list(profiles(pairs, d, connected))):
        lower = Table(pairs, colours, stage, connected, lower)
        yield lower


def isomers(degrees, connected=True, species=None):
    """Yield one vector per class under permutations preserving atom types."""
    for table in tables(degrees, connected, species):
        yield from table.outputs()


if __name__ == "__main__":
    import argparse
    import json

    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("degrees", type=int, nargs="+")
    ap.add_argument("--species", nargs="+")
    ap.add_argument("--allow-disconnected", action="store_true")
    ap.add_argument("--labelled", action="store_true")
    args = ap.parse_args()
    connected_mode = not args.allow_disconnected
    if args.labelled:
        iterator = Action(len(args.degrees)).labelled(args.degrees, connected_mode)
    else:
        iterator = isomers(args.degrees, connected_mode, args.species)
    for graph in iterator:
        print(json.dumps(graph))
