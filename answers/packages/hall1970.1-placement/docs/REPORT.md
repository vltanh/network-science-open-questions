# Correspondence with the placement draft

[The manuscript](paper.pdf) uses indices for vertices and sites from sets of the same cardinality. [The challenge](../lean/palomar/HallPlacement/Challenge.lean) identifies both sets with a finite type and represents each assignment by a permutation. In the [solution](../lean/palomar/HallPlacement/Solution.lean) the exported declarations belong to the namespace `HallPlacementChallenge`.

| Draft | Declaration | Interpretation |
| --- | --- | --- |
| Section 1 | `energy` | The ordered sum of connection weights times squared distances is twice the entrywise pairing. Only off-diagonal agreement with the negative Laplacian and vanishing row and column sums are needed. |
| Section 2 | `product_expansion` | Multiplication of the supplied projector sums gives the entry tensor. |
| Proposition 1 | `overlap` | Symmetry and the row Gram identity give the upper bound by the smaller trace. The proof uses the sum of squared residuals under projection. |
| Theorem 2 | `dual_bound` | Summation of feasible potentials over a common permutation gives the upper bound on its score. |
| Theorem 2 | `priced_certificate` | For arbitrary finite pairs of orthogonal projectors and real weights $t_k\le w_k$, the dual correction is bounded by the weighted discrepancy. A matrix with vanishing column sums permits arbitrary site prices. |
| Theorem 2 | `certificate` | The unpriced case takes the price term to be zero. |
| Theorem 2 | `placement_bound` | At zero prices the correction adds to $c\langle J,G\rangle-\sum_k w_k M_k$. The hypothesis `he` supplies the factorization of the entry tensor. The matrix $J$ need only be invariant under the chosen permutation. |

For the spectral instance, take $J$ to be the centring matrix. Then $\langle J,G\rangle=\operatorname{tr}G$ and $M_k$ is the smaller projector trace. The identification of the base with the projected optimum uses the ordered spectral bases in Section 2. The manuscript supplies this construction, the characterization of equality, assignment dual attainment, the linear program and the example proofs.

[Projection](../lean/HallPlacement/Projection.lean), [Assignment](../lean/HallPlacement/Assignment.lean) and [Placement](../lean/HallPlacement/Placement.lean) supply the proofs. The [audit](../lean/scripts/Audit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. Statement placeholders occur in the independent challenge. [Exact computations](../checks/verify.py) test the row certificates and enumerate balanced placements separately from the formal proofs.
