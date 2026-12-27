# Saturated families at a point of finite branching order

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Challenge](lean/palomar/Arms/Challenge.lean) · [Comparator](lean/palomar/Arms/comparator.json)

[Menger’s question](../../../questions/menger1927.2.json) asks for sets that meet at a point of branching order $n$, each simply branched there, and are saturated in a suitable sense. The proposed meaning of saturation is maximality under simultaneous enlargement by inclusion. The arms are subsets and have branching order one in their own relative topologies.

The draft gives an affirmative answer for points of positive finite branching order in regularly branched separable metric spaces. Its hypothesis (F) allows the finite bound on frontier components to depend on the scale at each point. In locally connected metric spaces it suffices to assume the order at the chosen point. Without local connectedness, the reading with only that pointwise hypothesis and no (F) remains open here.

[Theorem 3](docs/paper.pdf#page=2) shows that any given admissible family with at least two arms can be enlarged to cover the whole space. Alternating protected annuli keep arbitrarily small witnesses for each arm. [Section 6](docs/paper.pdf#page=6) constructs the initial family using disjoint connections, finite cuts and successive quotients.

Lean proves the numbered results. These include [Theorem 10](docs/paper.pdf#page=4) for arbitrary neighborhoods in locally connected separable metric spaces, the cut replacement lemmas and [Corollary 16](docs/paper.pdf#page=6) for open sets with finite frontier covers. The proof from the order bound to those open sets, and the reduction to a connected component using (F), are manuscript arguments. The [scope notes](docs/alignment.md) specify the formal gap.

## Reproduction

Use the [toolchain](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The scripts require Python 3.11 or later and its standard library.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/verify.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/verify.py) test assignment on and between the annular boundaries, cut replacement on finite graphs, and quotient connections through disconnected fibers. They illustrate discrete steps of the argument. The [proof replay](checks/replay.py) audits declarations and compares fresh exports from the trusted local build using Lean, Nanoda and verified Con-Ron.

The [archive](submission.zip) contains the standalone Lean project. Extract it into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project`. See the [credits](CREDITS.md) for sources and attribution.
