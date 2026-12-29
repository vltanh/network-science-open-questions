# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/PottsCover/Challenge.lean) · [Solution](../lean/palomar/PottsCover/Solution.lean) · [Proof dependencies](paper_routes.tsv)

`PottsCover` uses a simple graph and finite sets of vertices. `IsPartition` requires each vertex to belong to exactly one block, and every block to be nonempty. `arcs` counts ordered incidences and `score` divides the internal count by two. `offer` is the edge count minus the resolution penalty between disjoint sets. The subset transfer condition compares a destination offer with the split cost. `offer_split` and `offer_one` relate that cost to the surplus.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `accounting` | Surplus identity from ordered internal incidences. |
| Lemma 2 | `inequalities` | Single-vertex and adjacent-pair split inequalities. |
| Lemma 3 | `spanning` | Edge lower bound via growing a vertex set across positive cuts. |
| Theorem 4 | `blockCost` | Blockwise price inequality, including low vertices of degree one. |
| Theorem 5 | `vertexCover` | Existence of a fractional cover satisfying the price bound. |
| Corollary 6 | `subsetCover` | Existence under subset optimality via the empty destination and single-vertex moves. |
| Lemma 7 | `charge` | Degree charge for any fractional cover and comparison partition. |
| Corollary 8 | `comparison` | Comparison under the fractional cover cost hypothesis. |
| Lemma 9 | `returned` | Internal excess covers half the sum of prices. |
| Theorem 10 | `budget` | Simultaneous fractional cover, cost and corrected degree inequalities. |
| Theorem 11 | `edgeFloor` | Bound by the total available edge weight and the degree cap comparison. |
| Theorem 12 | `sharp` | Four-vertex path, subset optimality, exact quality and fractional cover lower bound. |
| Theorem 13 | `exactFloor` | Double stars of arbitrary order, subset optimality, degree bound and attainment, edge count and score. |

The existential formulation `CostBound` supplies a feasible cover. Minimizing over fractional covers, or simply taking the infimum, gives the statement in terms of the fractional vertex cover number. In the degree comparison any candidate partition can be used for the optimum. No step requires a maximization algorithm. The double star uses Boolean center labels and a private copy of `Fin n` for each center.

The corresponding Lean statements cover every numbered result. The interpretation by minimizing the cover cost, the comparison with previous bounds, the transfer description in prose and the computational search are outside the comparison targets. The literal minimum over uniformly dense partitions is supplied by the cited earlier proof.
