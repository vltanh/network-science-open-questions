# Formal scope

The [Challenge](../lean/palomar/EdgeMeans/Challenge.lean) specifies the numbered estimates in the [manuscript](paper.pdf). The [proof routes](paper_routes.tsv) give their dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `ratios` | Bound solutions of the normalized trace recurrence. |
| Lemma 2 | `counts` | Estimate a threshold count by trace powers in both directions. |
| Lemma 3 | `independent` | Adding a centered finite random variable increases an even moment of a constant. |
| Lemma 4 | `signs` | Rational margins for the sign of the difference of two expectations. |
| Lemma 5 | `power` | Compare powers on a bounded interval. |
| Theorem 6 | `translate` | Propagate a moment comparison through a shift of origin. |
| Theorem 7 | `surgery` | Estimate a weighted sum by incidence with a second family. |
| Theorem 8 | `likelihood` | Cauchy–Schwarz estimate under a finite change of measure. |
| Theorem 9 | `truncation` | Bound the clipping error by a restricted second moment and an exceptional term. |
| Theorem 10 | `convergence` | Pass to a limit with a uniform truncation error and a vanishing remainder. |

## Hypotheses

The trace inequalities apply to nonnegative lists and the recurrence bound assumes a cap on the coefficients. The Jensen estimate uses a finite probability distribution. The bounds for the positive and negative parts assume the analytic inequalities in the manuscript. The moment comparison uses given errors on raw moments, and the incidence estimate takes bounds on the row and column sums.

The likelihood and truncation inequalities hold for finite nonnegative measures. The convergence criterion assumes the limits of the clipped means and a bound on the clipping error. It permits an error tending to zero in the size parameter independently of the clipping level.

## Manuscript arguments

The main result is a manuscript argument. This includes the random matrix and graph constructions, Airy estimates, eigenvalue laws, rare event probabilities, graph switchings and their spectral cost. The proof uses [Huang, McKenzie and Yau](https://arxiv.org/abs/2412.20263v2), including their multipoint estimate, and [Landon and Yau](https://arxiv.org/abs/1712.03881). The comparison at a growing number of ranks uses supremum estimates from the proof of the latter paper’s fixed-rank statement. This step and the uniformity in the thresholds merit expert review.

The [finite checks](../checks/means.py) use exact arithmetic for the Airy initial values and the sign bounds, compare Gaussian moments from a generating series with the recurrence, enumerate common fixed points and invert a pairing operation with both a loop and a digon.
