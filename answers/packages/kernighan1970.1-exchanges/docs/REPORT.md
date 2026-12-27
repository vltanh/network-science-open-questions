# Correspondence with the exchange draft

[The manuscript](paper.pdf) concerns strict improvement of a fixed partition. The [Challenge](../lean/palomar/BalancedExchange/Challenge.lean) fixes the definitions and statements. The [Solution](../lean/palomar/BalancedExchange/Solution.lean) exports results from the [library](../lean/BalancedExchange) under `BalancedExchangeChallenge`.

## Conventions

`Balanced` requires every fiber of the label map to have size $n$. `cut` uses ordered pairs and real weights. Multiplication by two converts an undirected gain to this convention. `Pairwise` quantifies over all balanced assignments with departures from at most two distinct old labels. A swap bound only tests transpositions of individual labels. A stalled heuristic is insufficient evidence of pairwise optimality.

`Represents` constrains off-diagonal costs on ordinary vertices by offsets and a sum over common clusters. Nonnegativity of the coefficients and the hierarchy condition are separate hypotheses. The quartet and strong triangle tests are on distinct arguments. `MetricMatrix` includes zero diagonal, strict positivity between distinct points, symmetry and the triangle inequality.

For one exception the vertex and label sets use `Option`. The distinguished vertex receives the distinguished label in `complete`. On the ordinary vertices, `Reserved` prescribes $n-1$ blanks and $n$ members of each other color. `Uniform` requires only the full color sizes. `Equitable` compares the full colors within a cluster. The construction realizing a prescribed trade assumes this equity.

For arbitrary finite exception sets the combined domain is a disjoint sum. `Covers` asks for representatives of placements up to label permutations. The price test allows zero quotas. `proximity` compares with any balanced target and tests stability using the exception-free blocks of the incumbent. `FarExample` requires a deletion set of size at most the budget. Its `Distant` predicate includes an actual improvement and quantifies over all balanced improvements, so the lower bound survives any relabeling. It concerns the order of the radius for $d\ge2$. The exact one-exception radius is a separate statement.

## Statement alignment

| Draft | Export | Content |
| --- | --- | --- |
| Theorem 3 | `representation` | Produce a nonnegative hierarchy representation of symmetric four-point costs. |
| Lemma 4 | `four_of_rep` | Derive the quartet condition from the representation. |
| Lemma 5 | `flat_triangle` | Obtain the strong triangle test for constant offsets. |
| Lemma 6 | `metric_lift` | Existence of a common shift to genuine metric costs. |
| Section 2 following Lemma 6 | `lifted_four` | The quartet condition survives a common shift. |
| Section 2 following Lemma 6 | `lifted_strong` | The strong triangle test on distinct triples survives a common shift. |
| Section 2 following Lemma 6 | `lift_invariant` | The shift preserves balanced cut differences. |
| Theorem 16 | `gap` | Compare the global cut gap with pairwise swap bounds at the incumbent. |
| Corollary 17 | `stable` | No profitable swap implies global optimality under the representation. |
| Corollary 18 | `quartet_bound` | The gap estimate for symmetric four-point costs. |
| Theorem 19 | `sharp_gap` | Attain the bound with binary costs and caps supported on a prescribed pair. |
| Lemma 20 | `joined_cut` | Completion by the distinguished vertex gives the augmented cost. |
| Section 4 | `complete_spec` | Completion is balanced exactly for a reserved assignment. |
| Lemma 21 | `distinguished_difference` | The companion fees and the hierarchy give the exact difference. |
| Lemma 22 | `equity` | Stability on full colors implies equitable loads for positive coefficients. |
| Theorem 27 | `realize_uniform` | Realize each blank exchange within n + 1 edits with full colors and equitable loads. |
| Theorem 27, reserved case | `realize` | Apply the realization theorem with n minus one blanks. |
| Theorem 30 | `trade_gap` | Use equitable trade bounds once per departing blank. |
| Theorem 31 | `augmented_gap` | Translate the trade gap to augmented costs. |
| Theorem 32 | `radius` | A short trade improves whenever colored swaps fail and some target is cheaper. |
| Corollary 33 | `pair_radius` | A suboptimal pairwise optimum admits a short improvement touching at least three blocks. |
| Theorem 37 | `sharp_radius` | A single exceptional vertex forces both radius bounds with unit ordered gain. |
| Lemma 38 | `certificate_sound` | Adjusted label prices certify an optimum at fixed quotas. |
| Theorem 41 | `alternative` | Prices or strict improvement with each cluster load changing by at most one. |
| Corollary 42 | `certificate_iff` | The prices characterize optimality for nonnegative hierarchy costs. |
| Lemma 43 | `phase` | Bound the length of strict descent after a binary refinement of the costs. |
| Lemma 44 | `residual_difference` | Compute cut differences for fixed exceptional placement. |
| Section 8 | `grouped_price` | Price characterization for a fixed placement. |
| Theorem 45 | `global_certificate` | Test representative exceptional placements up to relabeling. |
| Theorem 49 | `proximity` | Match or improve every target within d n² edits under stability on the exception-free blocks. |
| Theorem 60 | `sharp_order` | For k at least three, n and d at least two, metric examples require the claimed edit and label orders. |

## Verification scope

The [dependency table](paper_routes.tsv) records numbered results used within proofs. The [audit](../lean/scripts/Audit.lean) traces dependencies through helper lemmas, checks the correspondence with theorem labels and inspects the axioms of the library and Solution. Permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The statement placeholders belong to the Challenge. The [comparison configuration](../lean/palomar/BalancedExchange/comparator.json) selects the exports above.

Lean proves the numbered mathematical statements. The paper derives the worst-case orders by combining Theorems 49 and 60 with the elementary bounds on edits and touched labels. It gives the running time arguments, the procedure for recognizing deletion sets and the implementation of the price search. The reduction to the published bin framework and the discussion of prior results are outside the Lean comparison.

The [executable checks](../checks/verify.py) use direct enumeration on small instances. They test the hierarchy against quartet obstructions, price certificates against unrestricted assignments, a prescribed trade against all feasible companions and the stability option against all possible deletion sets. The metric lower examples use doubled costs and gain two. Direct tests of all partitions of a selected pair fix the other blocks. Unrestricted tests keep every relabeling of each improving partition at small sizes. The finite checks do not establish universal bounds.

## Literature and scope of the question

[Kernighan and Lin, Section 3.1](https://doi.org/10.1002/j.1538-7305.1970.tb01770.x) do not prescribe a complexity class. [Grüttemeier, Morawietz and Sommer, Theorem 3.5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol349-wads2025/LIPIcs.WADS.2025.32/LIPIcs.WADS.2025.32.pdf#page=7) supply a general exact search. Its type count and radius may both grow with the input. Section 1 explains the use of exact totals for a budget. [Sanders and Schulz](https://algo2.iti.kit.edu/documents/kahip/highly_balanced.pdf#page=4) use selected cycles for balanced refinement.

[Iwamasa](https://arxiv.org/abs/1704.02836) gives the finite-coefficient exchange criterion on a two-block slice. [Karpinski, Lingas and Sledneu](https://lup.lub.lu.se/search/publication/3932383) optimize tree metric bipartitions. [Van Bevern et al.](https://arxiv.org/abs/1312.7014) use a grouping method at a vertex cover. The search on 27 December 2026 covered graph partitioning, simultaneous exchanges, tree metrics, discrete convexity, laminar assignments and proximity bounds, including citation chains, arXiv, GitHub, Palomar and Zenodo. It did not locate a prior statement of the sharp one-exception radius or the uniform multiple-exception bounds.
