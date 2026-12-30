# Column orientations and universal traversal of toroidal meshes

[AMS manuscript](docs/paper.pdf) · [Source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Credits](CREDITS.md)

[Chandra and coauthors, Corollary 6.6](https://homes.cs.washington.edu/~ruzzo/papers/resist.pdf) ask about the minimum traversal length for every local labelling and every start. For side $k\ge3$ and order $n=k^d$, the draft gives the lower bound $2n-4+(n-2)/(2d-1)$ and a necessary condition involving signed vertical counts in dyadic intervals.

For independent uniform letters the proposed median lower bound has order $k^3$ in the square case and $k^4/\log k$ in the cubic case. Below these scales by a factor tending to infinity, with high probability some choice of vertical orientations makes the walk miss an entire layer from some start. A deterministic vertical sweep traverses this restricted family in $n-1$ moves. The general deterministic comparison remains open.

## Checking the package

Use Python 3.11 or later, the [Lean toolchain](lean/lean-toolchain) and pinned Mathlib. From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/examples.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

[Finite checks](checks/examples.py) compare enumeration of short words and column orientations with the sine first moment and joint transition second moment. The moment comparisons use floating point with tolerance. The discovery inequalities and column sweep use integer tests.

For a clean replay extract [the archive](submission.zip) into an empty directory, build there with `lake build` and run `python3 -B checks/replay.py /path/to/extracted/project` from this package. Only Challenge uses `sorry`. The replay checks definitions, dependencies and fresh exports with Lean, Nanoda and verified Con-Ron.

Lean verifies the numbered finite estimates. The graph, discrepancy, spectral applications, probability and asymptotic arguments are manuscript proofs. Expert review remains open. The [Lean code](lean) uses the [Apache 2.0 license](lean/LICENSE).
