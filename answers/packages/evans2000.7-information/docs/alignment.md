# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Posterior/Challenge.lean) · [Solution](../lean/palomar/Posterior/Solution.lean) · [Proof dependencies](paper_routes.tsv)

A positive prior `a` and conditional rows `p` determine the output law `output a p`. The score is the log posterior minus the log prior and `info` is its expectation. The relation `dominates p q` tests each row against every submodular function. The operator `separate` forms the product of the individual row marginals, including for different coordinate alphabets.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `properScore` | Bound the expected score of a different channel. |
| Theorem 2 | `comparison` | Compare information under conditional supermodular order and submodular scores. |
| Theorem 3 | `defect` | Control the difference when an error term restores submodularity. |
| Theorem 4 | `exactCriterion` | Characterize comparison against every less dependent positive channel using a signed perturbation. |
| Lemma 5 | `productBound` | Bound information of the product channel by the sum of marginal informations. |
| Theorem 6 | `subadditive` | Prove the Shannon inequality under order relative to the row products and submodular scores. |
| Lemma 7 | `decouple` | Separate a scalar coordinate by summing the threshold covariance inequalities. |
| Theorem 8 | `factorCriterion` | Show submodularity of the score using posterior factors and the sign condition. |

The score inequalities require positivity. Where normalization is immaterial, Lean proves statements for unnormalized arrays. In Theorem 4 testing both constant signs fixes the row totals. Theorem 6 includes the prior and row normalizations explicitly. In Lemma 7 a finite sample space carries the variables and the test function is defined for natural ranks, used only up to the specified bound.

The induction from association to dominance, the mixed-difference specialization (2), the graphical applications of FKG and marginalization and the examples are manuscript arguments. Theorem 4 concerns the family of comparisons in supermodular order. It gives no necessity claim for the single Shannon inequality.
