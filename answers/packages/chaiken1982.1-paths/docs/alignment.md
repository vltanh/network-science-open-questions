# Scope of the comparison

[Chaiken, Section 5](https://doi.org/10.1137/0603033) asks for a combinatorial description of every minor and a combinatorial proof of the full circuit identity. [The manuscript](paper.pdf) uses a choice of acyclic marks. The input matrix has a finite vertex set, with entries in a commutative ring. Missing arcs have weight zero. Within each path the start and the vertices after it are distinct. An empty list ends at its starting vertex.

The [Challenge](../lean/palomar/PathMinors/Challenge.lean) and [Solution](../lean/palomar/PathMinors/Solution.lean) use the namespace `PathMinorsChallenge`. Corresponding declarations of the [library](../lean/PathMinors) use `PathMinors`. The [route table](paper_routes.tsv) records direct citations within the proofs. The array used to prove Theorem 4 also gives the specializations by restricting its entries.

| Paper | Declaration | Content |
| --- | --- | --- |
| Lemma 1 | `split` | Separate the empty list and split the rest at the first step. |
| Lemma 2 | `local_cancel` | Express each terminal sum by subtracting the marked first steps. |
| Lemma 3 | `mark_det` | The auxiliary matrix has determinant one. |
| Theorem 4 | `all_minors` | A signed sum of diagrams gives every minor for any acyclic marking. |
| Lemma 5 | `increasing` | Strictly increasing ranks imply acyclicity. |
| Theorem 6 | `acyclic_minors` | An increasing support leaves the linking sum. |
| Lemma 7 | `next_step` | A successor step is forced away from the diagonal. |
| Lemma 8 | `return_weight` | Closing the return path gives the circuit product. |
| Lemma 9 | `cut_acyclic` | Cutting one successor arc breaks the circuit. |
| Theorem 10 | `cycle_minors` | Factor a nonempty circuit minor using any selected target. |
| Corollary 11 | `full_cycle` | Evaluate the full circuit determinant. |
| Lemma 12 | `bottleneck` | A family of disjoint paths of nonzero weight uses distinct gates. |
| Lemma 13 | `two_gates` | Sum all simple paths across the gates for any matrix of return weights. |
| Theorem 14 | `universal` | A bordered return matrix realizes twice any rectangular matrix. |
| Corollary 15 | `unweighted` | Evaluate the integer determinant for identity return weights. |

## Interpretation and limits

* A permutation orders the chosen columns by pairing them with the rows. Only its restriction to the row set affects the minor. Any ordered pairing extends by matching the complements. Empty minors are allowed.
* The sum `linking` uses a permutation and auxiliary arcs, with prescribed ending rows. The manuscript explains the bijection with disjoint chains and the matching signs, and gives the sign-reversing cancellation for the row operation. Lean uses determinant multiplication and the slot formula directly.
* The circuit hypothesis uses a permutation with a full orbit from every vertex. Its weights may vanish. The exponent uses truncated natural subtraction for the empty vertex type.
* The routing predicate for Lemma 12 asks that each path have nonzero product. For arbitrary rings a product of nonzero entries may vanish. The graph obstruction itself depends only on the possible first steps, and applies to all structural paths. The specialization argument for algebraically independent weights, the field interpretation and the example of determinant one are manuscript arguments. The [enumerator](../checks/diagrams.py) checks the example separately.
* The assessment concerns the formal statements. The naturalness of the description, the historical interpretation of the question and priority are matters for mathematical review.
