# Deterministic geodesics on subsets with nearly uniform edge loads

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/SubsetPaths/Challenge.lean) · [Credits](CREDITS.md)

[Diaconis and Stroock](../../../questions/diaconis1991.2.json) compare geodesics chosen at random with one deterministic path for each ordered pair of vertices in the Johnson graph. Write $1\le k\le n/2$, $N=\binom nk$, and $L=\binom{n-2}{k-1}$.

**Published results suffice for a full routing table.** At each distance use geodesics as elements of a partition matroid, with one block per ordered pair. Apply [Király, Lau and Singh, Theorem 1](https://cs.uwaterloo.ca/~lapchi/papers/submodular.pdf) to the arc counts. The resulting table has length-weighted load $L+O(k^3)$ on every arc. Its Poincaré estimate matches the random-path order. No path choice on the full graph can certify a gap larger than $n(n-1)/(k^2(n-k)^2)$ by this estimate. When $n=2k$ the true gap is $2/k$.

**The proposed extension computes one route from its endpoints.** The algorithm takes time polynomial in $k$ and $\log n$, without a table or preprocessing. It gives every arc ordinary load $N/n$ and weighted load $L$ up to relative error $O(e^{-ck})$ for some absolute $c>0$. The construction pairs lists of elements recursively. A marked inverse test characterizes which routes can use an observed arc. A short walk on permutations and a binary code supply enough averaging for all arcs at once.

The [formal project](lean) proves the numbered finite statements, including a direct table rounding bound of $L+k^2$ on the upper side given the fractional path data. The local construction and its complexity and asymptotic guarantees are manuscript arguments. Unique paths on the distance chain recover the exact gap by a separate cut identity.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [routing tests](checks/paths.py) compare the inverse test with forward paths, and the [table tests](checks/table.py) round exact fractional flows.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/paths.py
python3 -B checks/table.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" SubsetPaths.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/SubsetPaths/comparator.json) is at `palomar/SubsetPaths/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
