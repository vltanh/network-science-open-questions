# Path tests for coloring sparse planted tripartite graphs

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Tree check](checks/tree.py) · [Lean correspondence](docs/alignment.md) · [Comparator](lean/palomar/ColorForest/comparator.json) · [Credits](CREDITS.md)

[Alon and Kahale](../../../questions/alon1997.1.json) ask for a proper three-coloring for every edge probability. The draft proposes a randomized polynomial-time algorithm for $p\ge 2.91/n$ with $n$ vertices per color, with success probability tending to one. In the [Blum and Spencer model](../../../questions/blum1995.3.json) of $N$ independently colored vertices the same bound is $p\ge8.73/N$.

The algorithm tests all simple paths of a chosen logarithmic size. A common spectral estimate orients reports from the exterior of each search forest. The tree recursion makes erroneous reports rare enough to sum over the tests. One correct anchor on each path leaves a graph of logarithmic search depth. The final coloring can differ from the planting. The polynomial has a large exponent.

Degree peeling covers nominal mean degree $2Np/3$ below any fixed bound strictly below $\inf_{z>0}z/(1-(1+z)e^{-z})$. The remaining interval up to $5.82$ includes mean degree four. One possible next step is to use restricted color lists to bound the depth of the decisions still requiring a choice among all colors.

## Reproduction

Use Python 3.11 or later and the pinned Lean toolchain. Run in this directory.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/tree.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The tree check uses integer enclosures for the score, warning, block and root recursions. It does not simulate the entire graph algorithm. The formal statements cover finite algebra, support of weighted warnings and combination of partial colorings. The spectral method, probability estimates, algorithm and asymptotics are manuscript arguments.

To check the [archive](submission.zip), extract it into an empty directory, run `lake build` there and then run `python3 -B checks/replay.py /path/to/extracted/project` here. Replay uses Lean, Nanoda and verified Con-Ron.
