# The largest share of eigenvector centrality

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/Broom/comparator.json) · [Credits](CREDITS.md)

For a connected simple graph, scale the largest entry of the principal adjacency eigenvector to one. Write $S$ for the sum of the entries. The largest share is $1/S$ and the sum of the deficits is $n-S$. Both [the share](../../../questions/ruhnau2000.2.json) and [the centralization](../../../questions/ruhnau2000.1.json) are maximized by minimizing $S$.

The proposed extremizer is a star through order eight. Starting at order nine, its centre has five leaf neighbours and one neighbour on a path of length $n-6$. The proof compares branches of a spanning tree with paths. A derivative estimate controls the spectral parameter near the extremal value. Expert review remains open.

## Checks

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/compare.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python comparisons use exact rational arithmetic. Lean covers the forest inequalities under profile assumptions, the scalar slope bound and the limiting identity. The extremal theorem is proved in the manuscript.

For a clean replay extract [the archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and check the comparator using Lean, Nanoda and verified Con-Ron.
