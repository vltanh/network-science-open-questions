# A split-depth criterion for domination of tree broadcasts

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/TreeOrder/comparator.json) · [Credits](CREDITS.md)

The [question](../../../questions/evans2000.9.json) compares domination for i.i.d. path events with simulation of noisy leaf experiments. The [Formal Phylogenetics draft](https://github.com/vltanh/phylogenetics-open-questions/blob/bcd891471428506432a7d20d1a81aa15d6480ec4/answers/packages/evans2000.9-domination-orders/docs/paper.tex) shows that neither order implies the other. This paper treats a family with a common depth and gives an explicit simulation criterion.

All four leaves are at depth $h$. The paths from the root form blocks by first edge. In $A_a$ the blocks have sizes $3,1$ and the triple splits at depth $a$. In $B_b$ they have sizes $2,2$ and both pairs split at depth $b$. Assume $1\le a\le b<h$.

* $A_a$ simulates $B_b$ at every common edge reliability $0<t<1$ exactly when $2b\ge h+a$. Each reliability allows a separate channel that must work for both root signs.
* $B_b$ cannot simulate $A_a$ at any interior reliability.
* $B_b$ dominates $A_a$ for path events exactly when $a=b$. The opposite path comparison always fails.

For $h=3$, $A_1$ and $B_2$ exhibit simulation without path domination, while $B_1$ and $A_1$ give the converse separation. The [formal scope](docs/alignment.md) distinguishes the probabilistic reductions from the signed-table results.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/orders.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The rational checks enumerate labeled leaf laws by propagating conditional probabilities along paths. They compare the compressed tables with the original outcomes, evaluate both decision tests and reconstruct the output law of the explicit channel. They include the equality case of the depth threshold, the two branches of the routing formula and the degenerate endpoints.
