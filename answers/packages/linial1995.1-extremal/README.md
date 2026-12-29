# Compressing finite graph metrics by distance differences

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/GraphExtrema/comparator.json) · [Credits](CREDITS.md)

For [the extremal problem](../../../questions/linial1995.1.json), let $M(n)$ be the largest isometric dimension among connected unweighted graphs on $n$ vertices. The draft gives

$$\lfloor 2n/3\rfloor\le M(n)\le n-(1-o(1))\frac{\log n}{\log\log n}.$$

The upper bound holds even for the supremum norm. For a metric with $m$ possible signed distance differences, put $N_0=1$ and $N_{k+1}=3+3mN_k$. At least $N_k$ points guarantee a saving of $k+1$ coordinates. The construction groups vertices by an order of the pivots and a common difference.

Complete multipartite graphs give the lower bound. The leading coefficient for general graphs remains open. Controlling the ranks for overlapping missing neighborhoods is one possible direction.

Lean verifies the recursive theorem and linear algebra lemmas. The [scope](docs/alignment.md) distinguishes the graph applications.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From the package directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/metric.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

For a clean build, extract [the archive](submission.zip) into an empty directory, run `lake build` there, then run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay audits the declarations and compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [integer tests](checks/metric.py) check all connected labelled graphs through order five, seeded graphs of varying density, larger complete graphs and multipartite examples with singleton parts.
