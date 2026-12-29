# Invariant bond thresholds and finite subgraphs of Cayley graphs

[Manuscript](docs/paper.pdf) · [AMS source](docs/paper.tex) · [Companion](docs/virtual.pdf) · [Companion source](docs/virtual.tex) · [Formal correspondence](docs/alignment.md) · [Comparator](lean/palomar/FiberBound/comparator.json) · [Credits](CREDITS.md)

For a Cayley graph of degree $d$, let $a=d-\iota_E$ be the supremum of the mean degrees of nonempty finite induced subgraphs. Let $b$ be the supremum of the expected root degrees of translation-invariant bond percolations with finite clusters almost surely. [Benjamini, Lyons, Peres and Schramm](https://doi.org/10.1007/s000390050080) [asked](../../../questions/benjamini1999.2.json) whether $a=b$ on every nonamenable Cayley graph.

**No.** On $C_3*C_2$ take the generators $u^{-1}tv$ with $u,v$ nonidentity in $C_3$ and $t$ generating $C_2$. This graph has degree four, $a=16/5$ and $b=28/9$. Invariant laws on finite clusters approach $b$ from below. At $b$ every invariant bond percolation has an infinite cluster with positive probability.

More generally take a finite group $H$ of order $k+1\ge 3$ in place of $C_3$. The corresponding graph has degree $k^2$ and

$$
a=\frac{2k^3}{k^2+1},\qquad b=2k\left(1-\frac2{(k+1)^2}\right).
$$

The proof bounds the edges available to pieces of a finite set in the fibers over a regular tree. A partition must account for the entire fiber, which gives a smaller bound. Periodic partitions approach that bound.

## Sharp universal comparison

On any infinite Cayley graph the supremum $b$ is unattained. For a nonamenable graph,

$$
\frac{da}{2d-a}+\frac18(2d)^{-1/(1-a/d)}\le b\le a .
$$

As the degree tends to infinity, the possible limits of $(a/d,b/d)$ on nonamenable Cayley graphs form exactly the region

$$
0\le x\le1,\qquad \frac{x}{2-x}\le y\le x .
$$

In particular the infimum of $b/a$ is $1/2$ and the supremum of $(a-b)/d$ is $3-2\sqrt2$. Neither is attained.

To obtain the lower estimate, let each vertex choose a translate of a fixed finite set by minimum random priority. The probability of agreement across an edge is the Jaccard similarity of the candidate sets. Reassigning isolated vertices gives the strict improvement. For sharpness, a family of Cayley graphs encodes a selection problem on sets with a random intersection size. The agreement bound uses the greedy assignment principle of [Angel and Spinka](https://arxiv.org/abs/1903.00632) and [Bavarian and coauthors](https://doi.org/10.4086/toc.2020.v016a012). Cartesian products with cliques give the rest of the region.

## Virtually free groups

The [companion article](docs/virtual.pdf) computes $a$ and $b$ by rational linear programs from the coset transitions of a free subgroup of finite index. In the least degree allowing a gap, a cubic tree of decagons has

$$
\iota_E=\frac6{11},\qquad a=\frac{27}{11},\qquad b=\frac{12}5 .
$$

For any finite list of group elements, observe which of them belong to the same cell of an invariant random partition into finite cells. The closure of the resulting pattern distributions is a computable rational polytope. Uniform finite lists permuted by translations have the same closure. No bound on cell diameter is needed to specify the program. A signed rational test attains its maximum on the polytope, even when no finite-cell law attains it.

For finite-alphabet constraints, see [Bowen's periodic approximation](https://arxiv.org/abs/math/0304344), [Li's domino problem](https://hexagonmath.org/abs/2612.07733v1) and the [formalization for strongly irreducible subshifts](https://zenodo.org/records/24962501). The finite-cell program uses local orientations and periodic cuts to handle unbounded classes.

The [linear programs](lean/FiberBound/VInvariant.lean), [marginal theorem](lean/FiberBound/VMarginal.lean) and [cubic example](lean/FiberBound/CubicWitness.lean) use the proof library of the main manuscript. The article explains the link to amenable invariant equivalence relations and why the polytope conclusion fails for groups containing $\mathbb Z^2$.

## Integer tiles and a torsion-free example

On $F_2=\langle u,v\rangle$ take a finite $A\subset\mathbb Z_{\ge0}$ with $0\in A$, $\gcd A=1$ and $k=|A|$. For the generators $u^jv^{\pm1}u^{-i}$ with $i,j\in A$, the [tiling criterion](lean/FiberBound/AxisCriterion.lean) gives

$$
a=2k,\qquad b=a\ \Longleftrightarrow\ A\text{ tiles }\mathbb Z\text{ by translations}.
$$

If $\delta$ is the supremal fraction covered by periodic packings of $A$, the [quantitative comparison](lean/FiberBound/AxisDensity.lean) is

$$
\frac{2k}{2k-1}(1-\delta)\le a-b\le(2k-2)(1-\delta).
$$

For $A=\{0,1,3\}$ the graph has degree $18$. It has [exact thresholds](lean/FiberBound/AxisExact.lean) $a=6$ and $b=104/19$. A charge on horizontal pieces balances special triples against their omitted points. A finite permutation action gives periodic laws approaching the upper bound.

## Formal scope

The [degree-four example](lean/FiberBound/Four.lean) and the [bond comparison and limit region](lean/FiberBound/Threshold.lean) use invariant laws on actual open edges. The [completion lemma](lean/FiberBound/Components.lean) relates them to finite-cell partitions. The [family calculation](lean/FiberBound/Main.lean) uses semidirect products acting on labeled fibers. The [statement guide](docs/alignment.md) describes the definitions, quantifiers and proofs. The identification with $H*C_2$, the canonical realization of an invariant law on its conull finite-cluster space and the interpretation via unimodular networks are in the manuscript.

## Verification

Use Python 3.11 or later and the [pinned Lean toolchain](lean/lean-toolchain). From this directory run

~~~sh
sha256sum -c MANIFEST.sha256
python3 -B checks/fibers.py
python3 -B checks/virtual.py
python3 -B checks/axis.py
(cd lean && lake build)
python3 -B checks/replay.py
~~~

The [finite checks](checks/fibers.py) test the local budgets, periodic states, priority orders on cycles, greedy assignment and balanced intersection weights. The [companion checks](checks/virtual.py) exercise the tree potentials, phase matchings, decagon prices and periodic line cuts. The [rank-two checks](checks/axis.py) test integer packing histories, charges and the explicit cells in free coordinates.

For an isolated build, extract the [archive](submission.zip) into an empty directory and run `lake build` there. Run `python3 -B checks/replay.py /path/to/extracted/project` from this directory. Replay checks the shared definitions and dependency map, audits the solution's axioms, then compares fresh exports with the Lean kernel, Nanoda and verified Con-Ron. The standalone Challenge contains statement placeholders. The solution does not import it.
