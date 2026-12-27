"""A quadratic arithmetic search for a short improving interchange."""

from itertools import combinations

from hierarchy import find_deletion
from partition import dimensions, result


def swap_gain(w, p, k):
    """Maximize the ordered gain among single swaps at the incumbent."""
    totals = [[0] * k for _ in p]
    for u, row in enumerate(w):
        for v, cost in enumerate(row):
            if u != v:
                totals[u][p[v]] += cost
    best = (0, None)
    for u, v in combinations(range(len(p)), 2):
        i, j = p[u], p[v]
        if i == j:
            continue
        gain = 2 * (totals[u][j] - totals[u][i] + totals[v][i] - totals[v][j] - 2*w[u][v])
        if gain > best[0]:
            best = (gain, (u, v))
    return best


class Trades:
    """Prefix prices and local recolorings for an equitable incumbent."""

    def __init__(self, tree, z, w, p):
        self.p = p
        self.blank = p[z]
        self.colors = tuple(sorted(set(p) - {self.blank}))
        self.fee = {v: tree.twice_offset[v] - 2*w[z][v] for v in tree.vertices}
        self.root = frozenset(tree.vertices)
        regions = set(tree.coefficient)
        regions.add(self.root)
        regions.update(frozenset([v]) for v in self.root)
        order = sorted(regions, key=lambda a: (len(a), sorted(a)))
        self.children = {s: [] for s in order}
        self.parent = {}
        self.count = {}
        self.low, self.high = {}, {}
        self.loss, self.gain = {}, {}
        # Each vertex points at its nearest processed ancestor.
        nearest = {}
        for s in reversed(order):
            if s != self.root:
                parent = nearest[min(s)]
                self.children[parent].append(s)
                self.parent[s] = parent
            counts = {i: 0 for i in set(p)}
            for v in s:
                counts[p[v]] += 1
                nearest[v] = s
            self.count[s] = counts
            low = self.low[s] = min(self.colors, key=counts.get)
            high = self.high[s] = max(self.colors, key=counts.get)
            if counts[high] > counts[low] + 1:
                raise ValueError("An ordinary swap can improve the incumbent")
            x = counts[self.blank]
            c = tree.coefficient.get(s, 0)
            self.loss[s] = self.loss.get(self.parent.get(s), 0) + 2*c*(x - counts[low] - 1)
            self.gain[s] = self.gain.get(self.parent.get(s), 0) + 2*c*(counts[high] - x - 1)

    def candidates(self):
        """List each possible trade at the first common ancestor."""
        for parent, children in self.children.items():
            prior_blank, prior_full = [], []
            refund = self.loss[parent] + self.gain[parent]
            for child in children:
                blank, full = [], []
                for v in child:
                    if self.p[v] == self.blank:
                        blank.append((v, self.fee[v] + self.loss[frozenset([v])]))
                    else:
                        full.append((v, -self.fee[v] + self.gain[frozenset([v])]))
                for left, right in ((prior_blank, full), (blank, prior_full)):
                    for a, x in left:
                        for b, y in right:
                            yield (x + y - refund, a, b)
                prior_blank.extend(blank)
                prior_full.extend(full)

    def redirect(self, q, parent, excluded, old, new):
        """Descend with a strict surplus, leaving all affected regions equitable."""
        while True:
            child = next((s for s in self.children[parent]
                          if s not in excluded and self.count[s][old] > self.count[s][new]), None)
            if child is None:
                return False
            if len(child) == 1:
                v = next(iter(child))
                if q[v] != old:
                    raise ArithmeticError("Overlapping side moves")
                q[v] = new
                return True
            parent, excluded = child, ()

    def recolor(self, a, b):
        q = list(self.p)
        # Remove b, carrying a missing high color up its branch.
        missing, q[b] = q[b], self.blank
        right = frozenset([b])
        while a not in self.parent[right]:
            parent = self.parent[right]
            high = self.high[parent]
            if self.count[parent][missing] < self.count[parent][high]:
                if not self.redirect(q, parent, (right,), high, missing):
                    raise ArithmeticError("Removal lacks a donor")
                missing = high
            right = parent
        fork = self.parent[right]
        left = next(s for s in self.children[fork] if a in s)
        request = missing
        if self.count[left][missing] > self.count[left][self.low[left]]:
            request = self.low[left]
            parent, exclude = fork, (left, right)
            while not self.redirect(q, parent, exclude, request, missing):
                exclude, parent = (parent,), self.parent[parent]
        # Carry the request down the other branch to a.
        while len(left) > 1:
            child = next(s for s in self.children[left] if a in s)
            low = self.low[child]
            if self.count[child][request] > self.count[child][low]:
                if not self.redirect(q, left, (child,), low, request):
                    raise ArithmeticError("Insertion lacks a donor")
                request = low
            left = child
        q[a] = request
        return q


def improve(w, p):
    k, n = dimensions(w, p)
    found = find_deletion(w, 1)
    if found is None:
        return None
    deleted, tree = found
    gain, pair = swap_gain(w, p, k)
    q = list(p)
    if pair is not None:
        u, v = pair
        q[u], q[v] = q[v], q[u]
    elif deleted and k > 1 and n > 1:
        trades = Trades(tree, deleted[0], w, p)
        gain, a, b = max(trades.candidates(), default=(0, None, None))
        if gain > 0:
            q = trades.recolor(a, b)
    answer = result(w, p, q)
    if (dimensions(w, q) != (k, n) or len(answer["moved"]) > n+1
            or answer["ordered_gain"] != max(0, gain)):
        raise ArithmeticError("Invalid short exchange")
    return answer
