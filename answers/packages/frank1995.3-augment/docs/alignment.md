# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/ShoreMatch/Challenge.lean) · [Solution](../lean/palomar/ShoreMatch/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In `ShoreMatch`, pieces are indexed by a finite type `I`. A map `c` identifies the clump of each piece, `r` marks the special pieces and `P` records membership. `Pieces` requires nonempty, pairwise disjoint pieces in each clump, a unique special piece and another piece for every piece. Unused values of `c` have no effect. `Ends I` pairs each index with a Boolean sign. True denotes the piece and false the union of the other pieces of that clump. `opp` reverses the sign. `Ordered` and `Compatible` give precisely the strict order and the shore conditions of Section 2.

An input edge occurrence has an index in `E`, with `x` labelling its ends in `Ends E`. The members of a projection have indices in one fibre of `c`. The definition `Connected` asks that every nonempty proper subset of that fibre have a crossing edge. If the projection is disconnected, one component violates this condition. If a cut has no crossing edge, no path in the projection crosses it.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `allocate` | A connected projection on each clump gives an allocation separating nonspecial pieces. |
| Lemma 2 | `encode` | An allocation gives an auxiliary matching with an injection from its exposed slots to input ends. |
| Lemma 3 | `improve` | A matching can attain minimum exposed cardinality while exposing only initially exposed vertices. |
| Lemma 4 | `decode` | Arbitrary admissible labels on exposed slots give a loopless pairing and allocation. |
| Theorem 5 | `transfer` | The paired list respects every input load and uses at most as many ends as every connected cover. |

`Matching` represents partners by an involution whose fixed points are the exposed vertices. A two-cycle must satisfy the specified adjacency in both directions. `Routed` gives an involution without fixed points on the output end set, distinct labels on paired ends and an allocation. If two nonspecial pieces of the same clump used one occurrence, one could choose signs giving the same end, contradicting `Blocked` and the allocation condition. Thus the list is a pseudocover. The comparison in Theorem 5 is against every connected cover with any finite occurrence index type. Each edge contributes exactly two ends.

The manuscript applies the theorem to undirected graphs in Section 4 and gives a matching test for degree budgets in Section 5. These applications are outside the Lean statements. They use the separator order, switches and skeleton theorem in Végh, the existence of a linear forest in Frank and Jordán and their application of Mader's cycle theorem. The independent finite checks use vertex deletion to test the graph conclusions.
