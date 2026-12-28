# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/FlipComparison) · [Challenge](../lean/palomar/FlipComparison/Challenge.lean) · [Solution](../lean/palomar/FlipComparison/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## The comparisons

The [drift estimates](../lean/FlipComparison/Drift.lean) bound the retained energy of an eigenmode under exclusive-neighbor weighting. In the paper the edge data $D,E,U$ come from neighborhood counts, squared differences and star energies. The inequality on each edge comes from the two eigenvector equations.

The [resampling estimates](../lean/FlipComparison/Pairs.lean) apply to the conditional colored partitions. The binary contrast bound is averaged over the next color. The martingale weights sum over times and histories. The eigenvalue estimate applies to forms evaluated on an eigenvector of $H$. The switch comparison on the whole space uses the operator inequalities separately.

The [marked comparison](../lean/FlipComparison/Marks.lean) uses directed arcs, an involution for their reversal and a prescribed mean at each tail. The adjacent mark lemma gives legality for a specific pivot. Signed commutation is algebraic and requires a separate check of admissibility. The routes have explicit fiber bounds and a quadratic cost input.

The [killing and signed estimates](../lean/FlipComparison/Main.lean) use column vectors, kill at time zero and charge each subsequent loss to the unrestricted chain. The Perron estimate takes a nonnegative direction and any real coefficient.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library and Solution. Comparator declarations are in the FlipComparisonChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `weighted` | Bound the energy retained after weighting edges by the exclusive count. |
| Lemma 2 | `decay` | Iterate an affine contraction with uniform residual. |
| Lemma 3 | `codegree` | Control perturbation rows in the codegree estimate. |
| Lemma 4 | `colors` | Bound weighted contrasts in a probability vector with small entries. |
| Lemma 5 | `increments` | Combine an averaged binary contrast with small martingale remainders. |
| Lemma 6 | `restrictCell` | Restrict a quadratic estimate to a subcollection of configurations. |
| Lemma 7 | `absorb` | Absorb the error using the cell variance bound. |
| Lemma 8 | `boost` | Infer a lower bound on a positive eigenvalue from the squared identity. |
| Lemma 9 | `line` | Lift the vertex Poincaré inequality to ordered pairs of adjacent arcs. |
| Lemma 10 | `adjacent` | Identify the legal flip between marks sharing a vertex. |
| Lemma 11 | `square` | Commute a switch and an edge mark as signed edits. |
| Theorem 12 | `marked` | Use fiber sizes to compare the total squared cost along the routes. |
| Lemma 13 | `killed` | Bound the mass lost by killing a chain on visits to a specified set. |
| Lemma 14 | `perron` | Estimate a signed discrepancy after separating one nonnegative direction. |

## Verification boundary

The graph representations, martingale and spectral arguments, external inequalities, construction and counting of the routes, asymptotic gaps and mixing bounds are manuscript proofs. In particular the Lean statements require the local hypotheses used in those arguments. The exact value of the regular Curveball gap and the conjectured flip time in Section 4.3 of the source remain open.

The [exact checks](../checks/flips.py) compare the proposed drift to direct walk counts, examine the doubleton count law and check quadratic forms by rational Schur complements. The checks use small labelled graphs, including complete graphs, matchings, disconnected inputs to the pair operators, cubic examples of the marked construction and switches in low-degree complements.

## Operator inputs

[Short's general degree preprint](https://doi.org/10.5281/zenodo.23295359) supplies the disjoint pair estimate before reducing it to the unweighted gap, the spectrum computation for equality projections, and the triple estimate. The paper specializes the weighted comparison to balanced slices and proves a strict improvement on cells with sparse overlap. [Short's regular case preprint](https://doi.org/10.5281/zenodo.24180369) gives the regular upper bound and discusses the order question.
