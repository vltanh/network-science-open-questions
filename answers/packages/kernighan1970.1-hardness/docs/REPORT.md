# Correspondence with the strict optimality draft

[Manuscript](paper.pdf) · [Formal statements](../lean/palomar/StrictExchange/Challenge.lean) · [Solution](../lean/palomar/StrictExchange/Solution.lean) · [Definitions](../lean/StrictExchange/Defs.lean)

## Scope

The input is a simple graph with unit vertex sizes and unit edge costs. An assignment gives a label to every vertex. `Balanced` fixes the size of every fiber. `Same` permits an arbitrary global permutation of the labels. `Strict` requires a strict cost increase whenever an inequivalent balanced partition retains any old fiber, even under a different name. Testing a particular sequence of Kernighan and Lin passes does not certify this hypothesis. For two labels, retaining one fiber forces equivalence.

The ordered cost counts both orientations of each cut edge. An ordered gain of two therefore saves one edge. `Encoding` specifies the whole classification, including absence of other ties. The fields `unique` and `complete` distinguish improving partitions modulo label permutations. The conclusions about the assigned routes concern cliques only. `movement` records loss at each old label, and `nearest` compares with all equivalent assignments. The parameters in the constructed encodings give positive gain and a nonempty set of labels.

`Simulation` applies to arbitrary finite groups and ports, including an empty port type. The graph is chosen before the labels. A supported round uses a label present in each group. The permutation fixes the multiplicity of contact costs, including loops and parallel contacts. Whole costs and matching cuts hold for every label function. Rounding quantifies over finite sets of labels. `CutMatching` requires the entire set of cut edges to form a matching. For example, a bipartition of the complete bipartite graph $K_{3,3}$ has a matching of size three but fails this hypothesis.

The formula theorem requires at least two clauses. In a single repeated-literal clause a position that is never first can still form a singleton clique. The dedicated clause for each variable lets the inverse read its value. Repeated literals, inconsistent prefixes and zero width are permitted.

## Comparison targets

The exported declarations have namespace `StrictExchangeChallenge`.

| Manuscript | Declaration | Statement |
| --- | --- | --- |
| Theorem 18 |`encode` | Represent cliques by all improving partitions, with exact gain, universal vertices and a unique nearest labeling. |
| Lemma 1 |`profile` | The equal departure profile determines the number of edits. |
| Theorem 27 |`simulate` | Simulate a permutation of contacts with exact whole costs and supported balanced rounding on split assignments. |
| Lemma 28 |`bisection_cost` | Determine the ordered cut modulo four for a cubic bisection. |
| Lemma 29 |`matched_swap` | Swap opposite labels to increase the ordered cost by four when the full cut is a matching of size at least two. |
| Theorem 30 |`sharp_rounding` | A transposition of ports forces equality in the rounding guarantee for every simulation. |
| Lemma 36 |`connected_union` | Lift the connectivity of any induced subset to its groups. |
| Theorem 37 |`recover` | Recover exactly the assignments at or below a reference cost within one contact of the optimum. |
| Lemma 38 |`dimensions` | Compute the base order and group size. |
| Theorem 39 |`cubic_encode` | Preserve the gain and equivalence classes in a connected cubic bipartite graph with connected blocks and a matching cut. |
| Theorem 40 |`first_bijection` | Use first true positions to count assignments of an ordered formula with dedicated clauses. |

## Evidence and limits

The [axiom audit](../lean/scripts/Audit.lean) covers the library and the Solution. It lists a declaration for each numbered result and traces dependencies through helper lemmas. The [proof references](paper_routes.tsv) describe the numbered results cited inside each proof. The finite margins argument uses [Hall's theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/31ce06eaadf4a200c0e1407c5f10953cf606b8f8/Mathlib/Combinatorics/Hall/Finite.lean). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Only the separate Challenge uses proof placeholders. [Comparator](../lean/palomar/StrictExchange/comparator.json) checks the exported targets. The [replay](../checks/replay.py) checks exports of a trusted local build using Lean, Nanoda and verified Con-Ron.

The formal statements are about finite graphs, assignments, formulas and costs. The manuscript explains how to produce the witnesses in polynomial time, obtain the complexity classifications, pad to a fixed distance fraction, and search under bounded internal degree. These algorithmic arguments, the external complexity results and the Python implementation are outside the Lean proof. The [tests](../checks/verify.py) check finite samples of the constructions separately. In particular they exercise $h=N=3$, the tie when $h=2$, the single-port equality case and formulas with repeated literals. The formal lower bound on the size of an improvement in the cubic family scales with the group size. The parameterized lower bound uses the other construction.

## Prior work

[Kernighan and Lin](https://doi.org/10.1002/j.1538-7305.1970.tb01770.x) discuss practicality on p. 293 and simultaneous interchanges on p. 303. The [general bin search](https://doi.org/10.4230/LIPIcs.WADS.2025.32) includes the fixed-size objective. Its exact test need not be fast on arbitrary input. [Sanders and Schulz](https://doi.org/10.1007/978-3-642-38527-8_16) use negative cycles in a restricted move model. The [companion draft](../../kernighan1970.1-exchanges/README.md) studies favorable cost structures.

[Garvardt et al., Corollary 2](https://doi.org/10.1007/s10479-026-07426-0) give parameterized hardness for bisection. The [Lean treatment of Minimum Bisection](https://github.com/vltanh/lean4-complexity/tree/4345701da8d550cd52143696fbf515b5b77e387b/Complexity/MinBisection) proves NP-completeness for an input graph and threshold. The present reduction supplies an incumbent and controls the entire set of improving assignments. [Bonnet, Proposition 6 and Corollary 2](https://arxiv.org/abs/2612.04558v1) treats cubic bipartite graphs for approximation hardness. The contact simulation in Theorem 27 preserves exact balanced costs on whole groups.

The search on 27 December 2026 covered citation chains for local search and partitioning, arXiv, GitHub, Palomar subject listings and Zenodo records via DataCite. It did not identify the strict multiway promise together with a bijection of all improving partitions and unit gain. The draft makes no priority claim.
