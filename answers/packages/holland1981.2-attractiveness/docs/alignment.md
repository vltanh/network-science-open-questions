# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ReceiverTest/Challenge.lean) · [Solution](../lean/palomar/ReceiverTest/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The table gives the declarations in `ReceiverTest` in order of use within each numbered result. The suffixes distinguish parts of a single argument. The comparator checks the matching declarations in `ReceiverTestChallenge`. In a product with a zero margin the corresponding logarithm has coefficient zero. The trial dyad distribution in the likelihood bound includes vanishing cell probabilities. All fitted parameters in that upper bound are positive.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1(a) | `full` | Energy identity for a centered column effect on the full square. |
| Lemma 1(b) | `loops` | Diagonal contribution to the squared norm. |
| Lemma 2(a) | `interaction` | Lower bound for the residual second moment of a mutual indicator. |
| Lemma 2(b) | `profile` | Quadratic optimization at a profile score. |
| Theorem 3(a) | `poissonFit` | Maximization of the full-square Poisson criterion in both designs with boundary factors. |
| Theorem 3(b) | `equalityGain` | Poisson deviance centered at the sample mean, allowing empty columns. |
| Lemma 4(a) | `quadratic` | Identity for centered quadratic column sums. |
| Lemma 4(b) | `residual` | Separation of the total deviance remainder. |
| Lemma 5(a) | `envelope` | Cancellation inequality applied to the derivative of the optimized remainder. |
| Lemma 5(b) | `jump` | Weighted Taylor error bound for a count of one. |
| Lemma 6(a) | `marginProxy` | Mutual product formula with the diagonal removed. |
| Lemma 6(b) | `productSquares` | Factorization of the squared norm of a product matrix. |
| Lemma 7(a) | `loopless` | Explicit margin-preserving transport off the diagonal with relative error bounds. |
| Lemma 7(b) | `fixedMargins` | Normalization for proportional columns and equal positive totals. |
| Lemma 8(a) | `logDifference` | Strict rational lower bound on the negative logarithm. |
| Lemma 8(b) | `kernel` | Sign of the Laplace kernel given the scalar logarithmic bound. |
| Lemma 8(c) | `strictKernel` | Strict sign on either side of the crossing at two. |
| Theorem 9(a) | `compareFit` | Exact dyad correction and a lower bound at unit reciprocity. |
| Theorem 9(b) | `entropy` | Upper bound on a dyad log likelihood by comparison with a trial probability vector. |
| Theorem 9(c) | `likelihoodUpper` | Bound for arbitrary positive fitted parameters given a feasible margin law. |
| Lemma 10(a) | `poissonMean` | Convergence, normalization and the logarithmic size-bias formula for the Poisson series. |
| Lemma 10(b) | `projected` | The optimal linear correction to the variance. |
| Lemma 11(a) | `endpoints` | Rational comparisons given bounds on the Poisson means. |
| Lemma 11(b) | `poissonEndpoints` | Values of the mean deviance at 9/20 and 1/2 on opposite sides of one. |
| Lemma 12(a) | `poissonSlope` | Differentiability and strict decrease of the weighted derivative of the normalized bias. |
| Lemma 12(b) | `poissonUnique` | Unique crossing of level one, positive derivative there and strict signs on each side. |
| Lemma 13(a) | `poissonVanish` | Reciprocal bound and decay of the normalized bias. |
| Lemma 13(b) | `poissonExpansion` | For every positive d the errors of the leading bias and derivative terms are bounded by 2/d² and 8/d³. |
| Lemma 14(a) | `tangent` | Deviance bound from the logarithm tangent. |
| Lemma 14(b) | `deviation` | Falling factorial calculation for the squared bound. |
| Lemma 14(c) | `mismatch` | Variance exclusion using the factorial moment estimate. |
| Lemma 14(d) | `poissonMismatch` | Convergence and a strict upper bound of two for the Poisson deviance variance on the bracketing interval. |
| Theorem 15 | `transfer` | Distribution comparison for nonnegative weights with explicit tail and approximation errors. |
| Theorem 16(a) | `normalDistance` | Midpoint lower bound and uniform upper bound for shifted normal approximations. |
| Theorem 16(b) | `normalThreshold` | Equivalence of a vanishing shift and uniform convergence of the difference under the stated approximations. |
| Lemma 17(a) | `logBracket` | Two-sided bounds on log(1+x) for nonnegative x. |
| Lemma 17(b) | `correction` | Uniform second-order error for the loopless dyad log partition. |
| Lemma 18 | `collisionGain` | Centered gain when receiver counts are at most two. |

## Scope of the distribution results

The paper establishes the likelihood-ratio limits. Lean verifies the deterministic statements above, including the unique crossing of the Poisson deviance mean, explicit bounds on its bias and derivative, the variance bound at the exceptional scale and the comparison of approximating normal laws. The profile calculation for the network, the interpolation and concentration estimates, the coupling and limit arguments, and the integral identity for the mean are manuscript proofs. In particular, the normal comparison requires bounds on the distribution functions, and the likelihood comparison requires feasibility of the trial dyads.

The paper cites the independent-arc degree test, sparse Poisson goodness-of-fit results and multinomial collision laws. The finite margin and distribution comparisons share arguments with the test of reciprocity listed in the [credits](../CREDITS.md).
