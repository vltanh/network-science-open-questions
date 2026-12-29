# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/CostBases/Challenge.lean) · [Solution](../lean/palomar/CostBases/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The witness uses vertices $0,1,2,3,4$ for $p,a,b,x,q$. The graph is a finite set of pairs ordered with the smaller endpoint first. `Fresh` requires added edges in that order outside the starting set. `neighbors` treats adjacency as undirected. For every nonempty vertex set, `Connected` asks that its closed neighbourhood be the whole graph or its external neighbourhood have size at least the connectivity parameter. A smaller neighbourhood separating this set from any remaining vertex violates connectivity. Conversely, after a disconnecting deletion any surviving component has external neighbourhood contained in the deletion. The vertex weights are nonnegative integers, a special case of real weights. The degree sum formula charges each end exactly once.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `obstruction` | The specified graph is connected, all distinct pairs have positive cost and fresh augmentations attain minimum cost two with different degree sums. |
| Lemma 2 | `component` | A set containing a prescribed vertex can be closed under two involutions with at most two fixed points counted across them. |
| Lemma 3 | `exchange` | The covered sets of best valid matchings satisfy the basis exchange property. |
| Theorem 4 | `bases` | With a feasible matching the covered sets of best matchings are exactly the bases of a matroid on the full ground set. |
| Theorem 5 | `projection` | The rank of a preimage is submodular on labels. With interchangeable copies, the total and all preimage rank inequalities characterize bases. |

In namespace `CostBases`, `Valid` describes an involution moving every mandatory vertex, with both orders of each matched pair allowed. `Best` minimizes total real weight of moved vertices and then their number. `Clones` is the equal-label replacement condition on bases. Mathlib's `eRk`, `eRank` and `encard` are finite here. The projection criterion tests the actual subset of copies, so it applies to any selection of the indicated counts.

The manuscript explains the constant total obstruction, the conversion between degree vectors and copy sets, greedy integrality, and the graph reduction. It uses the endpoint construction from the accompanying draft, Végh's published clump arguments, and results on square-free matchings and jump systems for targets near the order. These consequences and the additional graph examples are outside the Lean statements.
