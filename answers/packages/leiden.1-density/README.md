# Fractional vertex covers and sharp edge bounds for locally optimal Potts partitions

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/PottsCover/comparator.json) · [Credits](CREDITS.md)

[The Leiden question](../../../questions/leiden.1.json) asks for a lower bound before seeing a uniformly dense partition. Its minimum is zero on every simple unweighted graph, as shown in [Vu-Le, Section 1.1](https://github.com/vltanh/lean4-leiden-quality/blob/230a7af8fb1b7793fe10fc5459873c1b8931f353/docs/paper/main.pdf) and the [Lean proof for the singleton partition](https://github.com/formal-network-science/lean4-leiden/blob/b81b2c01d50de3dd81d659397be0e42a90276f72/Leiden/Bounds/Optimality.lean#L193-L211).

This draft treats uniformly dense partitions with no improving single-vertex move, including subset optimal partitions. Let $0<\gamma<1$, let $m$ count edges and let $\Delta\ge1$ bound the degrees. With $\tau_f$ the fractional vertex cover number, the Constant Potts Model quality satisfies

$$H(P)\ge (1-\gamma)\max\left\{\frac{\tau_f}2,\frac{m}{2\Delta-1}\right\}.$$

A half-integral fractional cover comes directly from the partition. Every internal edge contributes an excess payment to the second inequality. A path attains the cover bound and double stars attain the edge bound for every $1/2\le\gamma<1$. The comparison against the optimal partition has factor $2\Delta-1$. Sharpness here concerns the edge count.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). Run these commands in the package directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/cover.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits every library declaration and compares fresh exports with the Lean, Nanoda and verified Con-Ron kernels.

The [exact checks](checks/cover.py) enumerate simple labelled graphs and partitions up to order five at rational resolutions. They calculate transfers by rescoring the whole partition, check the prices and budgets, evaluate the double stars and show why ruling out whole-block merges alone is insufficient.
