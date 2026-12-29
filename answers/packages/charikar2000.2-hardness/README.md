# The complexity of directed density with disjoint vertex sets

[AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DisjointDensity/comparator.json) · [Credits](CREDITS.md)

[Charikar](../../../questions/charikar2000.2.json) asks for the complexity of maximizing the number of arcs from $S$ to $T$ divided by $\sqrt{|S||T|}$ when the sets are disjoint. The draft proves NP-completeness of the rational threshold problem even for unweighted regular graphs with both directions of each edge. In contrast, the [flow problem](../../../questions/charikar2000.3.json) permits selecting the same vertex on both sides.

Given a graph on $2a$ vertices, the construction produces a graph on $2M$ vertices in which every optimal pair is a bisection into whole blocks. Its score is $M-2c_*/M$ for minimum bisection cost $c_*$. An exact scaling identity for duplicating vertices rules out additive error $O(N^{1-\varepsilon})$ in polynomial time for any fixed $\varepsilon>0$ unless $\mathrm{P}=\mathrm{NP}$, where $N$ is the order of the input to the approximation algorithm. A conditional expectation argument gives a deterministic factor two approximation.

Lean checks regularity, threshold equivalence and scaling. The manuscript supplies the complexity arguments from [Simple Max Cut](https://doi.org/10.1016/0304-3975(76)90059-1) and the rounding argument. Expert review is open.

## Checks

Use Python 3.10 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/density.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The Python checks compare maximum cuts with padded complement bisections through order five. For symmetric inputs of orders two and four they test regularity and every bisection score. At order two they enumerate every disjoint pair on the output up to permutations of identical vertices and compare all threshold witnesses with the predicted sets. For every loopless directed graph of order three they test doubling by exhaustive optimization and run the rounding algorithm on every pair with positive score.

For a fresh replay extract [the Lean archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
