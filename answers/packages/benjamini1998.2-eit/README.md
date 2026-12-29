# Exponential intersection tails above the bond percolation threshold

[Hexagon preprint](https://hexagonmath.org/abs/2612.11101v1) · [Preprint source and Lean proofs](https://hexagonmath.org/src/2612.11101v1) · [Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Formal scope](docs/alignment.md) · [Comparator](lean/palomar/StarGap/comparator.json) · [Credits](CREDITS.md)

## Question and answer

At Rick Durrett's suggestion, [Benjamini, Pemantle and Peres](https://arxiv.org/pdf/math/9701227#page=15) asked whether random paths to infinity in $\mathbb Z^d$, $d\ge 3$, can have exponential intersection tails at every rate above the bond critical probability $p_c$. For a law on paths from the origin, the rate $\theta$ is admissible if independent paths $P,Q$ satisfy $\Pr(|E(P)\cap E(Q)|\ge k)\le K\theta^k$ for some finite $K$ and all $k$. Edges are unoriented and counted without multiplicity.

**No.** The infimum $p_{\mathrm{EIT}}$ of admissible rates satisfies

$$
p_c < p_{\mathrm{EIT}} < 1,\qquad p_{\mathrm{EIT}}-p_c=\Theta(d^{-3}) \quad (d\to\infty).
$$

In dimension three the gap is at least $10^{-6}$. On an infinite connected vertex-transitive graph of finite degree with $p_c<1$, equality of the thresholds holds exactly on trees.

The obstruction applies even to real coefficients of sum one on simple paths stopped at the sphere of radius $n$. For some $p>p_c$ the energy

$$
\sum_{P,Q}a_P a_Q p^{-|E(P)\cap E(Q)|}
$$

grows at least exponentially in $n$ on every such transitive graph containing a cycle. Thus allowing negative coefficients and optimizing anew at each radius does not restore the sharp threshold for this path second moment.

## Proof and prior work

The proof changes the distribution of the open edges at a vertex and rescales the path indicators. This preserves their inner products exactly while lowering the chance of connection. On lattices a detour around a square supplies a third colored neighbor. In high dimensions the choice of perturbation can depend on which such detours are already visible. The matching upper bound uses long pieces of nonbacktracking walk joined by independent bridges conditional on the pieces. For graphs with cut vertices the proof instead varies the mass of isolated cycles inside the blocks.

[Benjamini, Pemantle and Peres](https://doi.org/10.1214/aop/1022855749) proved existence of a rate below one on the lattices in the [question](../../../questions/benjamini1998.2.json). [Kesten's path moment estimate](https://www.statslab.cam.ac.uk/~grg1000/books/hammfest/13-hk.pdf#page=20) implies the leading large-dimension upper bound. [Lyons and Peres](https://rdlyons.pages.iu.edu/prbtree/book.pdf) discuss the energy method on trees and general graphs. [Hoffman's example](https://sites.math.washington.edu/~hoffman/publications/eit.pdf) separates transience of percolation clusters from existence of any exponential rate. [Gu, Hutchcroft and Li](https://arxiv.org/abs/2611.30115) use exponential intersection tails on coarse oriented routes. The exact lattice rate, its next asymptotic coefficient and the possible benefit of signed coefficients remain open here.

## Formal scope

The [Lean proof](lean/StarGap/PathLaw.lean) establishes $p_c<p_{\mathrm{EIT}}$ on nearest-neighbor integer lattices of dimension at least two given $0<p_c<1$. The [dimension-three proof](lean/StarGap/Three.lean) establishes $p_c+10^{-6}\le p_{\mathrm{EIT}}$ given $1/5\le p_c\le 1/2$. The bond threshold is defined by crossing finite regions. The path sampler can be any probability space with measurable coordinates. Paths need only have infinite range.

The [statement guide](docs/alignment.md) specifies the finite signed inequalities and the hypotheses of the cycle and block estimates. The high-dimensional asymptotics, transitive classification and passage from signed region estimates to the signed threshold have mathematical proofs in the manuscript. The classical bounds on the bond threshold are external inputs.

## Verification

For the [Hexagon 2612.11101v1 source archive](https://hexagonmath.org/src/2612.11101v1), run `ln -s ../../paper.tex anc/docs/paper.tex` from the extracted root so that the included checker can read the manuscript labels. The package commands below use the repository layout.

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/stars.py
python3 -B checks/geometry.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [star checks](checks/stars.py) enumerate configurations and paths on an octahedron. The [weighted checks](checks/geometry.py) use exact rational arithmetic for nonuniform star perturbations, numerical bounds, conditional tilts on a finite bipartite graph, a signed mixture, cycle variations and the expansion over marks.

For an isolated build, extract the [archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay checks the shared definitions and dependency map, audits the solution's axioms, then compares fresh exports using the Lean kernel, Nanoda and verified Con-Ron. The standalone Challenge contains statement placeholders. The solution library does not import it.
