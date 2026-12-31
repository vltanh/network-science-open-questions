# Approximating directed density on disjoint vertex sets

[Hexagon preprint](https://hexagonmath.org/abs/2612.11080v2) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.11080v2) · [AMS manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/DisjointDensity/comparator.json) · [Credits](CREDITS.md)

[Charikar's question](../../../questions/charikar2000.2.json) in [Section 6, page 94](https://doi.org/10.1007/3-540-44436-X_10) concerns the complexity of maximizing

$$d'(G)=\max_{S\cap T=\varnothing}\frac{e_G(S,T)}{\sqrt{|S||T|}}$$

over nonempty sets. Its rational threshold problem is **NP-complete**. The [unrestricted flow problem](../../../questions/charikar2000.3.json) permits both roles for one vertex.

## A sharp boundary near the complete graph

Represent each undirected edge by both arcs. If the missing edges form paths and cycles, a dynamic program computes the optimum in $O(N^3)$ operations. The problem is NP-complete when the missing edges form a connected bipartite $k$-regular graph, for every fixed $k\ge3$. [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) give Simple Max Cut hardness in Theorem 1.2. Their proof of Theorem 1.3 uses padding by isolated vertices and complementation to pass to bisection. The density reduction uses blocks to enforce a bisection despite allowing unequal sets and unused vertices. The [Lean reduction](lean/DisjointDensity/FixedDegree.lean) starts at Simple Max Cut and ends at the integer threshold comparison. Split rows cost at least two missing edges each and can save at most one external edge. On these instances every maximizer is a bisection into whole blocks.

## Approximation and overlap

A deterministic polynomial-time algorithm attains $0.51$ on arbitrary directed graphs with nonnegative rational arc weights. It uses reciprocal eligibility thresholds, antipodal vectors for conflicting roles and a potential that charges both side sizes. The [mixture certificate](checks/rounding.py) uses rational arithmetic.

Approximating within any ratio greater than $(43+21\sqrt{10})/(47+21\sqrt{10})$ is NP-hard, even on symmetric simple expanders of fixed degree. This bound uses [Håstad's parity gap](https://doi.org/10.1145/502090.502098). A separate implication of [recent Max Cut work](https://hexagonmath.org/abs/2612.03595v1) gives hardness at $0.926$.

[Ma et al.](https://doi.org/10.1145/3483940) ask about limiting the overlap $|S\cap T|$. For every fixed rational $0<\theta<1$, each of the constraints $\le$, $=$ and $\ge$ at $\lfloor\theta N\rfloor$ gives an NP-complete problem. For each of these problems, including the disjoint case, there is no polynomial-time additive approximation of error $O(N^{1-\varepsilon})$ on graphs of order $N$ for any fixed $\varepsilon>0$ unless $\mathrm P=\mathrm{NP}$.

## Formal scope

Lean checks the finite reductions from Simple Max Cut, exact duplication, the transfer from dart and mixing data, the parity gadget, overlap inequalities and the scalar rounding estimates. The [correspondence](docs/alignment.md) lists the hypotheses and identifies the arguments in the manuscript, including computational complexity, external hardness results, probability and numerical implementation. Expert review is open.

## Checks

Use Python 3.11 or later with assertions enabled and the pinned Lean toolchain.

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/density.py
python3 -B checks/complement.py
python3 -B checks/rounding.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The checks compare cuts, bisections and density optima on small graphs, test the dynamic program at each pair of side sizes and verify the continuous rounding bound using rational intervals. For a fresh build, extract [the Lean archive](submission.zip) into an empty directory and run `lake build` there. From this package run `python3 -B checks/replay.py /path/to/extracted/project` to audit the axioms and compare fresh exports with Lean, Nanoda and verified Con-Ron.
