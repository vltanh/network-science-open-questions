# Degree sequences of minimum-cost vertex connectivity augmentations

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/CostBases/comparator.json) · [Credits](CREDITS.md)

[Végh's Conjecture 5.1](../../../questions/vegh2011.3.json) fails even with strictly positive pair costs. Put a pendant vertex at each of two corners of a triangle. Give the third corner node cost zero and every other vertex cost one. Each pendant vertex needs a new incidence. Joining the pendants or joining both to the free corner makes the graph 2-connected at minimum cost two. The degree sums differ.

With initial connectivity at least $k-1$, the draft proves a base polytope result for arbitrary real node weights by minimizing size among minimum-cost augmentations. Without this tie break the conclusion holds exactly when the cheapest solutions have equal size. Strictly positive node weights suffice. The argument uses the [endpoint transfer construction](../frank1995.3-augment/docs/paper.pdf) and [Végh's switches](https://doi.org/10.1137/100787507).

For $k\ge n-3$ the positive results hold without an initial connectivity requirement. The general extension of the tie-breaking theorem to lower initial connectivity remains open here.

Lean verifies the cost obstruction, basis exchange for best matchings covering mandatory vertices, and rank inequalities for interchangeable copies. The graph reduction and consequences are in the manuscript. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/bases.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The finite check tests the pendant example and a disconnected variant. It enumerates graphs through order five, using nondecreasing degree order at order five, and vertex weights from $\{-1,0,1\}$. It compares the optimal vectors with all integer points of the rank inequalities. For the single increment it also compares the vectors with labelled matchings on a separator skeleton after inserting all negative-cost pairs.

Extract [the archive](submission.zip) to an empty directory and run `lake build` there for an isolated replay. From this package run `python3 -B checks/replay.py /path/to/extracted/project` for the axiom audit and comparison with Lean, Nanoda and verified Con-Ron.
