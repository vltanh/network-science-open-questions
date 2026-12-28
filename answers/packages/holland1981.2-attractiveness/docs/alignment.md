# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ReceiverTest/Challenge.lean) · [Solution](../lean/palomar/ReceiverTest/Solution.lean) · [Proof dependencies](paper_routes.tsv)

Each row links the numbered statement to the declaration in `ReceiverTest`. In the Poisson gain formula the summand at zero uses Lean's real logarithm at zero multiplied by zero. The calibration inequalities take explicit bounds on the input moments and logarithms. The distribution comparison uses finite sums of nonnegative weights and includes probability measures as a special case.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `full` | Energy identity for a centered column effect on the full square. |
| Lemma 2 | `loops` | Diagonal contribution to the squared norm. |
| Lemma 3 | `interaction` | Lower bound for the residual second moment of a mutual indicator. |
| Lemma 4 | `profile` | Quadratic optimization at a profile score. |
| Theorem 5 | `equalityGain` | Poisson deviance centered at the sample mean, allowing empty columns. |
| Lemma 6 | `quadratic` | Identity for centered quadratic column sums. |
| Lemma 7 | `residual` | Separation of the total deviance remainder. |
| Lemma 8 | `envelope` | Cancellation inequality applied to the derivative of the optimized remainder. |
| Lemma 9 | `jump` | Weighted Taylor error bound for a count of one. |
| Lemma 10 | `marginProxy` | Mutual product formula with the diagonal removed. |
| Lemma 11 | `fixedMargins` | Equality of proportional and prescribed column sums at a fixed point. |
| Lemma 12 | `projected` | The optimal linear correction to the variance. |
| Lemma 13 | `kernel` | Sign of the Laplace kernel given the scalar logarithmic bound. |
| Lemma 14 | `endpoints` | Rational comparisons given bounds on the Poisson means. |
| Lemma 15 | `tangent` | Deviance bound from the logarithm tangent. |
| Lemma 16 | `deviation` | Falling factorial calculation for the squared bound. |
| Lemma 17 | `mismatch` | Variance exclusion using the factorial moment estimate. |
| Theorem 18 | `transfer` | Distribution comparison for nonnegative weights with explicit tail and approximation errors. |

## Scope of the distribution result

The main theorem is a manuscript result. Its proof uses the normal equations for both designs, a contraction estimate, the profile Hessian, replacement of independent blocks in a characteristic function, interpolation of the likelihood, a fixed point on the observed margins and a Poisson coupling. The probabilistic estimates, asymptotic implications, distribution theory, integral identities and verification of the hypotheses for the directed model are outside Lean. The rational and decimal checks exercise specific finite cases.

[Related work](paper.pdf) includes the degree test with zero reciprocity and sparse Poisson goodness-of-fit tests. The independent-arc reciprocity problem shares the product-margin identities. Identifying the transition when sender odds have no uniform comparability remains open here.
