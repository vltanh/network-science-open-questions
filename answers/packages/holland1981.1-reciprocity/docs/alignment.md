# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/DyadScore/Challenge.lean) · [Solution](../lean/palomar/DyadScore/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The comparison uses real arrays on finite index types. A permutation that is its own inverse represents arc reversal. The mutual count is half the sum over both orientations. Weighted finite sums represent expectations. In the distribution comparison the reference variable is the absolute value of a shifted Gaussian. Its distribution function is Lipschitz even at zero.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `moments` | First and second moments of the efficient contribution on a dyad. |
| Lemma 2 | `minimum` | Optimality of a weighted orthogonal residual against admissible shifts. |
| Lemma 3 | `overlap` | A common subrow bounds the difference of weighted averages. |
| Lemma 4 | `oscillations` | Coupled row and column oscillation inequalities give the degree fit bound. |
| Lemma 5 | `expansion` | Mutual pair count expansion for an involution. |
| Theorem 6 | `fitted` | The additive part vanishes from the score difference under the margin identity. |
| Lemma 7 | `remainder` | Orthogonality and pointwise errors bound the quadratic approximation. |
| Lemma 8 | `trace` | Expected quadratic loss given the covariance entries of a centered fit. |
| Lemma 9 | `cancellation` | The constant term in the bias vanishes under additive orthogonality. |
| Lemma 10 | `squeeze` | Quadratic bounds at the comparison point and optimum control the likelihood gain. |
| Theorem 11 | `transfer` | A radius error and an exceptional mass bound transfer distribution estimates. |
| Lemma 12 | `exampleTypes` | Exact odds, residual contrast, bias and information in the type example. |
| Lemma 13 | `replication` | The scalar ratio is unbounded under the indicated information scaling. |
| Lemma 14 | `marginProxy` | The fitted mutual sum of a product of margins has a diagonal correction. |
| Lemma 15 | `fixedMargins` | A shared total removes the proportionality constant in the column equations. |
| Lemma 16 | `poisson` | The Poisson profile at positive count is maximized by the observed ratio. |
| Lemma 17 | `zeroCount` | The zero-count profile has its supremum at zero. |

## Interpretation and limits

Theorems 6 and 11 assume respectively the single orthogonality equality supplied by the margin equations and quantitative probability bounds on a finite sample space. Lemma 10 assumes quadratic bounds supplied by integrating the profile curvature. In Lemma 14 the identity also holds for the totalized division at zero. In Lemma 17 the coefficient of the logarithm vanishes, which gives the continuous extension to zero.

The manuscript proves the probabilistic model interpretation and asymptotic statements. Its projection estimates, likelihood maximization, concentration, central limit arguments, curvature comparison, correction and local power, realization by separated types, sparse fixed point and Poisson approximation are outside the Lean comparison. In particular the kernel checks do not imply the limiting laws on their own.

## Review

Independent automated checks addressed the pinned finite statements, the growth assumptions, reverse covariances, quadratic variance, sparse boundary and calibration, the local tilt and the replicated examples. The [reproducible checks](../checks/reciprocity.py) test finite instances and arithmetic. Mathematical review by a subject specialist remains open.
