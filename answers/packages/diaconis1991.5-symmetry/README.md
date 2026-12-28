# Sharp conductance bounds for prescribed edge orbit sizes and diameter

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/OrbitCuts/Challenge.lean) · [Credits](CREDITS.md)

[Diaconis and Stroock](../../../questions/diaconis1991.5.json) ask how much symmetry suffices for the simple random walk conductance $h$ of a graph of diameter $D$ to satisfy $h\ge1/(2D)$. [Chung, Theorem 7.1 and Example 7.4](https://doi.org/10.1090/cbms/092) gives the edge-transitive bound and a family of abelian Cayley graphs violating it.

## Prescribed orbit proportions

Fix $D\ge2$ and a list of positive rational proportions summing to one, repetitions allowed. Let $a$ be the least proportion. Among finite connected simple graphs of this diameter whose full automorphism group has these orbit proportions on undirected edges, the proposed sharp bound is

$$\inf_G D h(G)=a/2.$$

The infimum is strict on each individual graph. For every even $q\ge4$ the manuscript constructs an abelian Cayley example with precisely these proportions and $D h(G)=a q/(2(q-1))$. Its normalized spectral gap equals $2h(G)$. A separate family of graphs with trivial automorphism group satisfies $h(G)\ge1/(2D)$.

The [Lean library](lean/OrbitCuts) treats finite cut estimates, the diameter, a walk-count criterion, parameter choices and spectral bounds. The graph constructions, identification of the full edge orbits, product eigenbasis and extremal conclusions are manuscript arguments.

## Reproduction

Use Python 3.11 or later and the pinned Lean project. The [checks](checks/orbits.py) use exact arithmetic and the Python standard library.

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/orbits.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

To replay from a fresh [archive](submission.zip) extraction, run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" OrbitCuts.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [comparator](lean/palomar/OrbitCuts/comparator.json) is at `palomar/OrbitCuts/comparator.json` from the archive root. Replay checks fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
