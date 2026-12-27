# Sharp peeling bounds from frontier patterns

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/FrontierDepth/Challenge.lean) · [Credits](CREDITS.md)

**An arbitrarily long path on the frontier of the $k$-core can be gone before the count begins.** For $k\ge4$ the minimum number of productive parallel rounds from $G_{k-1}$ to $G_k$ is zero for every path length. If the path must lie in $G_{k-1}$, the minimum is one. These are the full frontier and restricted frontier readings of [Seidman's question](../../../questions/seidman1983.1.json) on [p. 280](https://doi.org/10.1016/0378-8733(83)90028-X).

Join each path vertex to a vertex of $K_{k+1}$. Each endpoint has degree at most two, so the path peels away while forming $G_{k-1}$. To keep the path in $G_{k-1}$, give each vertex enough clique neighbors for total degree exactly $k-1$. The entire path then disappears together.

**When does length force time?** For $k\ge3$ and a path of $t>0$ edges with at least $k-2$ core neighbors per vertex, the sharp bound is $\lfloor t/2\rfloor+1$. With exactly that many contacts and no extra edges, the path loses its ends in each round. The [diagram](docs/paper.pdf#page=1) illustrates the alternatives at $k=4$.

Theorems 2 and 3 determine feasibility and the minimum for any finite frontier pattern. At each vertex add its specified positive lower bound on core neighbors to its degree in the remaining pattern. If the weighted $k$-core is nonempty, the pattern cannot occur. Otherwise its extinction time is the minimum, starting from the weighted $(k-1)$-core for the full frontier and from the whole pattern for the restricted frontier.

## Reproduction

Use Python 3.11 or later and the Lean toolchain and dependencies pinned in [lean](lean). From the package directory run

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/peeling.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" FrontierDepth.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [archive](submission.zip) contains the Lean project. The [comparator](lean/palomar/FrontierDepth/comparator.json) is at `palomar/FrontierDepth/comparator.json` from its root. The replay compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
