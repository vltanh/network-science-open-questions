# The typical isometric dimension of a dense random graph

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/RandomMetric/comparator.json) · [Credits](CREDITS.md)

[Problem 8.6](../../../questions/linial1995.8.json) allows the target norm to depend on the graph. The draft gives the following bounds with high probability for every fixed $0<p<1$.

$$c_p\frac{n}{\log n}\le\dim G(n,p)\le C_p\frac{n\log\log n}{\log n}.$$

The lower bound uses norming functionals at distance-two pairs. Common neighbors force their matrix to vanish on the nonedges of an auxiliary random graph, where the real minrank theorem applies. For the upper bound, independent color classes carry short sign vectors. A subspace of the space of all evaluation coordinates inherits the target norm.

The dimension is sublinear. Its order remains open within a factor of $\log\log n$. One direction is to use the signs of the norming functionals along with the zero pattern.

Lean verifies the deterministic matrix obstruction, coordinate estimates and embedding. The [scope](docs/alignment.md) distinguishes the random graph applications.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/metric.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [integer tests](checks/metric.py) verify joint frequencies for the auxiliary graph on disjoint vertex pairs by enumeration at order six. They check all distances through order five and on seeded examples at different densities.
