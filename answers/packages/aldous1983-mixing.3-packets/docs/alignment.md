# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/PacketMix/Challenge.lean) · [Solution](../lean/palomar/PacketMix/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The finite inequalities in the paper are independent of the choice of the deck law. Interval endpoints are natural numbers. The functions act on all positions and fix the exterior of the interval. Scalar costs use natural logarithms. Only pairs with positive second coordinate or both coordinates zero occur in the uses of the relative entropy integrand. The formal operations are total at zero.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `slide` | Moving the cut by one gap realizes the forward cycle on the entire interval. |
| Lemma 2 | `exchange` | The endpoint transposition followed by the shorter cycle equals the longer cycle. |
| Lemma 3 | `swap_cost` | Scalar Jensen–Shannon divergence is bounded above and below by multiples of the squared root difference. |
| Lemma 4 | `projection` | Summation over a fiber contracts squared Hellinger distance. |
| Lemma 5 | `uniform_cost` | Pointwise comparison with the density of a uniform label costs at most a logarithmic factor. |
| Lemma 6 | `marginal` | The row defect of a doubly stochastic matrix is controlled by the other rows. |
| Lemma 7 | `convexity` | Weighted simultaneous aggregation of both arguments contracts the fair exchange divergence. |
| Lemma 8 | `thinning` | A diminishing increment condition gives a lower bound after random thinning and an upper bound by the singleton sum. |
| Lemma 9 | `drift` | The signed mean and downward second moment imply the potential estimate at large separations. |
| Theorem 10 | `occupation` | The averaged potential drift on a finite space forces accumulated contact probability. |
| Lemma 11 | `contraction` | Summing a delayed decrease inequality controls the final defect by its initial value. |
| Theorem 12 | `iteration` | Repeated time shifts give a geometric bound. |
| Theorem 13 | `decay` | Averaging the comparison on each time scale gives the geometric bound with additive costs. |

## Interpretation and limits

The occupation estimate uses finite probability weights, a nonnegative separation process and a nonnegative array of charges. In the application, separation and initial scale are divided by the mean packet length. The charges are probabilities of being at distance at most $48K$. The last theorem uses a positive integer time for each scale and a nonincreasing nonnegative defect sequence.

The main mixing result is a manuscript proof. The cut pattern allocation, comparison on disjoint intervals, use of entropy concavity under permutations, drift hypotheses for the two-card process, passage to a random time, conditional entropy decomposition and interpretation of the delay estimates are outside the Lean statements. The lower bounds, estimates of asymptotic order and conversions to total variation are manuscript arguments. The numerical examples are finite tests.

## Review

Independent review covered the entropy and probability arguments, real-valued packet lengths, the finite label conventions and the hypotheses of the formal statements. The comparison checks the declarations in the table. It does not certify the mathematical interpretation of the arrays or the priority of the results.
