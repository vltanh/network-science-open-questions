# Source interpretation and proof correspondence

[Turán, §I, p. 441](https://real-j.mtak.hu/7297/) asks for a finite minimum. For triples the chosen family $H$ must contain a member inside every $k$-set. The complementary family contains no complete triple system on $k$ vertices. The covering and forbidden-clique conventions therefore have opposite signs for the same improvement.

## Published bounds

[Goodman](https://doi.org/10.1080/00029890.1959.11989408) determines the minimum $M(n)$ number of monochromatic triangles. [Bluskov, de Heer and Sidorenko](https://doi.org/10.1002/jgt.23021) give $T(n,5,3)\le M(n)$ for $n\ge17$ except $27$. See [Proposition 1, Theorems 2 and 3, and Corollary 4 of the authors’ version](https://arxiv.org/pdf/2205.13905v3#page=2). For $n=2t$ this comparator is $2\binom t3$. For $n=2t+1$ it is $\lceil nt(t-2)/6\rceil$. The finite claims in [Theorem 1](paper.pdf) use the rational expression before rounding, so they imply strict improvements for the stated orders.

[Keevash, §9](https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf#page=26) gives his construction with Mubayi using directed cycles. [Sidorenko, §1](https://arxiv.org/pdf/2009.12955v2#page=1) records the disjoint-union inequality for repeated systems. The finite proof assigns each vertex independently to a system, in proportion to the capacity, and combines systems of possibly different capacities.

## Preprints and formalizations

[Ma and Zhao, Theorem 1.1](https://arxiv.org/abs/2612.29241v1) give a strict improvement for the complementary clique density for every $k\ge5$. Their §2 introduces the added tripartite family and a general criterion for avoiding induced five-cycles. Their §3 gives the redirection for six-sets. In the colouring of the [draft](paper.pdf), $Y_2,Y_3$ are cliques, each complete to its corresponding $Z_i$, and $QS$ is blue. Only $Y_1Q$ varies. The proof checks coverage for this choice by class recursion.

The comparison in §5 applies to [equation (3) on p. 6](https://arxiv.org/pdf/2612.29241v1#page=6) with the specified weights and probabilities. The bound on the gain is valid over all $0\le\varepsilon<1/632$, including every admissible choice there. At $k=6$ the comparison is conditional on the triple lying inside $V$ on both sides, so both gains receive the factor $(2/5)^3$. At $k\ge7$ their §4 uses a single replacement. The block formula in Theorem 2 also permits repetitions. The comparison leaves the optimum over other parameterizations open.

Hong Haomiao’s [Palomar entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000055-v1.json) and [Lean repository](https://github.com/dumbjack/turan-k5-lean/tree/62db03bfbe15b5ce390b794f69083d4d29b16562) concern $k=5$ and $\varepsilon=10^{-8}$ in the preprint. The December 2026 search covered work on the finite five-set bound, induced five-cycles, directed partitions, references to Ma and Zhao, arXiv, GitHub, Palomar and Zenodo. It found no source giving the explicit thresholds or class weights in this draft. The numerical comparisons make no claim about all possible constructions.

## Formal scope

The [Challenge](../lean/palomar/TuranTriples/Challenge.lean) gives its own definitions. The [Solution](../lean/palomar/TuranTriples/Solution.lean) uses [Defs](../lean/TuranTriples/Defs.lean). The finite system is a set of three-element subsets of `Fin n`. The statement quantifies over all subsets of the target size, including those with points that lie in no selected triple. `Bound` uses an unrounded rational multiple of $\binom n3$. `Bonus` uses the integer inequality obtained by multiplying by six. Its parameter is twice the saving, so $s>0$ suffices. In both signatures the required coverage is explicit.

| Manuscript | Lean proof |
|:---|:---|
| Lemma 3 | [Patterns](../lean/TuranTriples/Patterns.lean) gives the pair rows and arrow rules. [Checker](../lean/TuranTriples/Checker.lean) proves that the bit mask recursion excludes every sorted witness. [Capacity](../lean/TuranTriples/Capacity.lean) proves symmetry, the forced colour when $S$ is present and the independence bounds. The formal search checks emptiness at the required depth. The intermediate word counts are reproduced in [arithmetic.py](../checks/arithmetic.py). |
| §3, equations (3) and (4) | [Ordered](../lean/TuranTriples/Ordered.lean) relates a count on ordered distinct triples to six times the family size. [Goodman](../lean/TuranTriples/Goodman.lean) treats red loops by inclusion and exclusion and subtracts the rainbow term. It proves the identity underlying the saving directly. The published extremal characterization of $M(n)$ is background. |
| Theorem 1 | [Rows](../lean/TuranTriples/Rows.lean) and [Plan](../lean/TuranTriples/Plan.lean) compute the scores from the sizes of the residue groups. [Profiles](../lean/TuranTriples/Profiles.lean) gives the polynomial identities with the remainder. [Finite](../lean/TuranTriples/Finite.lean) proves `even_bonus`, `odd_interval` and `odd_bonus` with the indicated endpoints. For $z=2$ the sign of the slope is checked separately at $b=1$ and $b\ge2$. |
| Theorem 2, five-sets and six-sets | [Template](../lean/TuranTriples/Template.lean) proves finite averaging by exchanging each of the distinct vertices’ labels with a fresh independent label. [Count](../lean/TuranTriples/Count.lean) and [Weights](../lean/TuranTriples/Weights.lean) prove `five` and `six` by the ordered label count in the verification paragraph. This direct count includes the redirected arrows and replaces the probability shortcut (5) in Lean. |
| Theorem 2, equations (1) and (2) | [Union](../lean/TuranTriples/Union.lean) proves additivity of capacity bounds and cubically scaled probabilities for disjoint systems. [Blocks](../lean/TuranTriples/Blocks.lean) proves `blocks` for all nonempty combinations and `uniform` for $m\ge4$. |
| §5 | [Results](../lean/TuranTriples/Results.lean) proves `comparison` over real parameters by a nonnegative polynomial factorization. |

The integer weights on $V$ are doubled in the six-set count, with weight $N$ on each outside class. The residue is an element of `Fin r`, tested only for equality. The construction requires no field operations or invertibility assumption. In the finite refinement the group identifiers are relabeled by an equivalence to an initial segment. The proofs allow both empty groups and repeated labels on different vertices.

[Metadata](../lean/palomar/TuranTriples/formalization.yaml) identifies the comparator targets. [Audit](../lean/scripts/Audit.lean) checks axiom dependencies including private helpers. The [comparator replay](../checks/replay.py) uses Lean, Nanoda and verified Con-Ron. The arithmetic script independently checks the tables, rational probabilities and representative scales at each group boundary.

The finite estimates leave the first even counterexample and the exact general minimum undetermined. The case $k=4$ is the tetrahedron problem.
