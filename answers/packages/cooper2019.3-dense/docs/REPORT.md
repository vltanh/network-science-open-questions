# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/FlipProfiles) · [Challenge](../lean/palomar/FlipProfiles/Challenge.lean) · [Solution](../lean/palomar/FlipProfiles/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## From local estimates to the profile

The [drift estimates](../lean/FlipProfiles/Drift.lean) treat a cut indicator, a second moment recurrence and a real quadratic increment for the complementary flip. In the pivot identity, $P$ and $Q$ are the allowed endpoint sets and the difference of their coordinate sums comes from the complementary eigenvector. The scale transform applies while the one-step test remains at least $-2$.

The [discount and layer estimates](../lean/FlipProfiles/Layers.lean) use discounted increments with one-step orthogonality to the accumulated error. The matching is a fixed-point free involution. The class sum bound applies to the top eigenvalues of the transposition sums on the first $m$ labels of a layer. The maximal coefficient belongs to a partial matching. The evaluation and norm estimate uses the point mass projection divided by $n^j$ and the corresponding Charlier polynomial of the overlap.

The [profile transfer](../lean/FlipProfiles/Main.lean) measures a probability deficit using the positive part of one minus the density. The limiting likelihood is eventually at least one. The resulting loss vanishes outside a finite range, so the probability deficit has a limit given atom convergence and vanishing likelihood error.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. Comparator declarations are in the FlipProfilesChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `cut` | Bound the change in a cut by a crossing indicator on the middle edge. |
| Lemma 2 | `thinning` | Iterate the variance inequality for thinned survival counts. |
| Lemma 3 | `pivot` | Compute the summed quadratic increment at one ordered pivot. |
| Lemma 4 | `energy` | Evaluate the edge energy on a unit eigenvector. |
| Lemma 5 | `increment` | Bound the squared contribution of participating labels. |
| Lemma 6 | `transform` | Control the drift and size of a transformed increment. |
| Lemma 7 | `lower` | Accumulate a discounted lower bound along a path. |
| Lemma 8 | `fluctuation` | Control the discounted innovations by a second moment estimate. |
| Lemma 9 | `witness` | Characterize legal flips in the complement of an involutive matching. |
| Lemma 10 | `classSum` | Bound the maximum from the recurrence for the transposition sums. |
| Lemma 11 | `layer` | Estimate an eigenvalue from a maximal matrix coefficient. |
| Lemma 12 | `projection` | Compare the evaluation kernel to a test function in quadratic mean. |
| Lemma 13 | `stability` | Bound the error in a finite loss formula by the likelihood error. |
| Theorem 14 | `profile` | Deduce the limiting variation distance from likelihood approximation and atom limits. |

## Verification boundary

The combinatorial and probability models, contraction hypotheses, spectral and representation arguments, moment and likelihood asymptotics and resulting mixing estimates are manuscript proofs. The theorem in Lean does not establish the likelihood approximation on matchings. The fixed-degree upper bound and the order of mixing throughout the intervening degree ranges remain open.

The [exact checks](../checks/profiles.py) count ordered walks for regular graphs at $4\le n\le7$, compare their drift to the matrix formula, and test the participation and coupon bounds. On perfect matchings they verify the transposition formula on partial matching indicators, overlap moments, and the equality of the slowed jump and uniform re-pairing distributions by rational arithmetic.
