# Switching with exact vertex connectivity

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Proof coverage](docs/REPORT.md) · [Lean statements](lean/palomar/ExactSwitch/Challenge.lean) · [Credits](CREDITS.md)

**Both universal assertions fail at connectivity one.** This is a partial answer to [taylor1981.1](../../../questions/taylor1981.1.json). The [original problem](https://doi.org/10.1007/BFb0091828) asks about switchings within realizations of a degree sequence with fixed vertex connectivity. The case of each fixed $k\ge2$ remains unresolved here in general.

* In a loopless multigraph take a triangle $ABC$ and a pendant vertex $D$ with $AB=x$, $AC=y$, $AD=BC=t$ for integers $x,y\ge1$ and $t\ge2$. Any switch leaves a spanning cycle. The path $C,A,B,D$ of multiplicities $y+t,x,t$ has the same labelled degrees and connectivity one.
* In a pseudograph double each edge of the path $A,B,C$ and place $p\ge2$ loops at $A$. Every nontrivial switch disconnects the support or makes it complete. The path $B,A,C$ with doubled edges, $p-1$ loops at $A$ and one at $B$ has the same labelled degrees and connectivity one.

In each example the starting graph is isolated even up to isomorphism. The [drawings](docs/paper.pdf#page=2) give the multiplicities.

**A positive case for every $k\ge0$.** At order $k+2$ with maximum degree at most $k+1$, the labelled realizations of connectivity $k$ are connected by independent switches in either graph type. The missing pairs must form a nonempty matching. The degree bound ensures that the surplus copies form a matching as well.

## Reproduction

Use Python 3.11 or later and the Lean toolchain and dependencies pinned in [lean](lean). From the package directory run

```sh
sha256sum -c MANIFEST.sha256
python3 -B checks/switches.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/replay.py
```

For a fresh extraction run

```sh
sha256sum -c submission.zip.sha256
mkdir -p "$HOME/.local/state/agent-scratch"
project="$(mktemp -d -p "$HOME/.local/state/agent-scratch" ExactSwitch.XXXXXXXX)"
unzip -q submission.zip -d "$project"
(cd "$project" && lake build)
python3 -B checks/replay.py "$project"
```

The [archive](submission.zip) contains the Lean project. The [comparator](lean/palomar/ExactSwitch/comparator.json) is at `palomar/ExactSwitch/comparator.json` from its root. The replay compares fresh Challenge and Solution exports with Lean, Nanoda and verified Con-Ron. Proof placeholders occur only in the Challenge.
