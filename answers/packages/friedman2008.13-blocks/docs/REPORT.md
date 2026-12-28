# Formal scope

The [manuscript](paper.pdf) studies induced subgraphs of walk graphs. The [Challenge](../lean/palomar/HigherBlocks/Challenge.lean) specifies the formal statements. The [proof routes](paper_routes.tsv) give their dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `support` | Bound the mean of the positive part using its support mass. |
| Lemma 2 | `ellipse` | Convert a centered bilinear estimate to a product bound. |
| Theorem 3 | `mixingBound` | Control the positive pairing by support masses and energies. |
| Theorem 4 | `phase` | Relate the positive energies of consecutive phases. |
| Lemma 5 | `splitCap` | Bound the product of the positive and negative support factors. |
| Theorem 6 | `separation` | Bound the scale factor at a phase with nondecreasing balance. |
| Theorem 7 | `complexMode` | Bound complex eigenvalues admitting a sign-changing real phase. |
| Theorem 8 | `compression` | Control the dominated pairing using the original matrix. |
| Theorem 9 | `survival` | Propagate a lower bound for survival under scalar recurrences. |
| Theorem 10 | `perron` | Estimate the deficit of a normalized radius from its power. |
| Lemma 11 | `iterate` | Iterate a contraction with bounded drift. |
| Theorem 12 | `firstVisit` | Estimate the error from the centered recurrence and the first-visit pairing. |

## Interpretation

The weighted space is finite. The mixing hypothesis is a squared covariance inequality for all pairs of real vectors. Entrywise domination means $0\le C_{ij}\le M_{ij}$. The complex eigenvalue theorem assumes a unit phase for which the positive and negative parts of the real projection both have positive squared norm. Its proof maximizes the product of these norms over the unit circle and compares the phase to its predecessor under the eigenvalue rotation.

The compression theorem uses scalar bounds for the original matrix applied in a pairing and in the corresponding pairing with absolute values. The survival and first-visit estimates take scalar recurrence inequalities. The Perron estimate converts a lower bound on $\rho^m$ to a bound on $1-\rho$.

## Manuscript scope

The interpretation via irreducible components and algebraic multiplicities, singular value calculation, marker construction, operator estimates for rare deletions, trace formulas and localized examples are manuscript arguments. Lean does not construct the walk graphs, prove the probabilistic hypotheses or deduce the limiting trace.

The [checks](../checks/blocks.py) count roots by reciprocal-polynomial reduction for induced binary and ternary block graphs. They compare the endpoint formula with direct walks on a regular multigraph and distinguish linear and cyclic tests. Exact rational checks cover rare visits in a reset chain and the escape constant of the two-loop tangle.
