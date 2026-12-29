# Asymptotic uniformity beyond the square-root scale in the Steger–Wormald algorithm

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/EdgeOrders/comparator.json) · [Credits](CREDITS.md)

The draft refutes the [predicted failure above the square-root scale](../../../questions/steger1999.5.json) in the total variation sense. For $1\le d<n$, even $nd$ and $d=o(n^{2/3})$, a run of the Steger–Wormald algorithm succeeds with probability tending to one. The sampled graph after restarts approaches the uniform labelled simple regular graph in total variation. For example, even degrees of order $n^{3/5}$ meet these conditions.

For $d=O(n^{2/3})$ the one-run mass of every graph is at least $\exp(-O(d^3/n^2)-o(1))$ times its uniform mass. This implies positive limiting lower success probability. Total variation convergence at degrees of order $n^{2/3}$ or larger and matching pointwise upper bounds remain open here.

A centred interaction on marks of adjacent edges changes the measure used to average over edge orders. Its entropy cost and gain compensate a loss of $d^2/(12n)$ in the logarithmic path comparison. [Lean](docs/alignment.md) verifies deterministic inequalities, swap algebra, the cancellation of leading constants and the transfer through restarts. The graph enumeration, conditional estimates and summation are manuscript arguments.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/orders.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract the [archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [exact checks](checks/orders.py) compare direct generation against the ordered path formula on finite regular graphs, and test residual pair expansions, rank swaps and the integrals of the kernel.
