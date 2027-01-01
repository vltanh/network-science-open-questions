# The largest share of eigenvector centrality

[Hexagon preprint](https://hexagonmath.org/abs/2701.00627v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2701.00627v1) · [AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Broom/comparator.json) · [Credits](CREDITS.md)

For a connected simple graph, scale the largest entry of the principal adjacency eigenvector to one. Write $S$ for the sum of the entries. The largest share is $1/S$ and the sum of the deficits is $n-S$. Both [the share](../../../questions/ruhnau2000.2.json) and [the centralization](../../../questions/ruhnau2000.1.json) are maximized by minimizing $S$.

For orders three through eight the star is the unique maximizer and its centre is the peak. From order nine the peak has five leaf neighbours and one neighbour on a path of length $n-6$. The maximum share tends to $1/4$ from above. A graph with nearly the same share at large order must resemble this broom near its peak, and the weight outside a long initial segment must be small.

For $n\ge64$ the unique runner-up is the tree obtained by moving the tip of the path one step toward the root to create a terminal fork. Only the optimal broom has $S\le4$, and only the forked broom lies in the interval $4<S\le4+128\cdot2^{-n}$. The proof does not determine the smallest order from which this classification holds. Expert review remains open.

## Checks

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/compare.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [Python tests](checks/compare.py) use exact rational arithmetic. The [Lean development](lean/) starts from the adjacency equations of a finite simple graph. It proves the Perron properties, the extremal bounds with attainment and equality cases, stability and the interval characterization of the runner-up.

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and check the comparator using Lean, Nanoda and verified Con-Ron.
