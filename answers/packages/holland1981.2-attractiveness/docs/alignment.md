# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ReceiverTest/Challenge.lean) · [Solution](../lean/palomar/ReceiverTest/Solution.lean) · [Comparator](../lean/palomar/ReceiverTest/comparator.json)

The main theorem is `ReceiverTest.wilksCriterion`. The additional conclusions are `criticalWindow` for the displacement, `knownCriterion` and `pluginCriterion` for the normal approximations, and `collisionLaw` and `matchingLaw` for the discrete limits. These results assume `comparable` and `graphNull`, together with the respective degree hypotheses for the limits.

## Statistical model

An observation in `Row n` consists of an adjacency array with ignored diagonal and an auxiliary count vector. The law `graphNull` specifies the unordered dyads by independence and their probabilities. The count vector may be constant. In the sparse argument `poissonCoupling` supplies a probability space with the same graph distribution and an independent Poisson array across cells. The array and the graph on that space are dependent.

In `receiverGain` both likelihoods fit unrestricted real logits, including the reciprocity parameter. Centering the column effects amounts to adding their average to the row effects and subtracting it from the columns. The two suprema accommodate zero margins. The reference `chiLaw` is the distribution of a sum of independent squared standard normals. Both the main theorem and Theorem A compare distribution functions in Kolmogorov distance.

The sum of the true sender odds is `degree`, the expected mean out-degree is `expectedDegree` and the observed mean is `sampleDegree`. The statistic `pluginZ` equals zero on the empty graph. In `matchingShift` the logarithmic term vanishes for a matching of size zero or one. At size one the coefficient is zero and Lean sets the logarithm of zero to zero.

## Proofs

The table uses names in `ReceiverTest`. The comparator uses the corresponding names in `ReceiverTestChallenge`, dropping the `Cubic` qualifier on `cubicMoment`. The library lemmas for the joint event, residual bounds and large-degree corollary are audited directly. Letters in parentheses mark parts of the proof. The intermediate results with hypotheses on the scores and the coupled likelihood separate the distribution argument from the model estimates.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1(a) | `full` | Energy identity for a centered column effect on the full square. |
| Lemma 1(b) | `loops` | Diagonal contribution to the squared norm. |
| Lemma 5(a) | `interaction` | Lower bound for the residual second moment of a mutual indicator. |
| Lemma 5(b) | `profile` | Quadratic optimization at a profile score. |
| Theorem 7(a) | `poissonFit` | Maximization of the full-square Poisson criterion in both designs with boundary factors. |
| Theorem 7(b) | `equalityGain` | Poisson deviance centered at the sample mean, allowing empty columns. |
| Lemma 8(a) | `quadratic` | Identity for centered quadratic column sums. |
| Lemma 8(b) | `residual` | Separation of the total deviance remainder. |
| Lemma 9(a) | `envelope` | Cancellation inequality applied to the derivative of the optimized remainder. |
| Lemma 9(b) | `jump` | Weighted Taylor error bound for a count of one. |
| Lemma 13(a) | `marginProxy` | Mutual product formula with the diagonal removed. |
| Lemma 13(b) | `productSquares` | Factorization of the squared norm of a product matrix. |
| Lemma 14(a) | `loopless` | Explicit margin-preserving transport off the diagonal with relative error bounds. |
| Lemma 14(b) | `fixedMargins` | Normalization for proportional columns and equal positive totals. |
| Lemma 15(a) | `logDifference` | Strict rational lower bound on the negative logarithm. |
| Lemma 15(b) | `kernel` | Sign of the Laplace kernel given the scalar logarithmic bound. |
| Lemma 15(c) | `strictKernel` | Strict sign on either side of the crossing at two. |
| Theorem 16(a) | `compareFit` | Exact dyad correction and a lower bound at unit reciprocity. |
| Theorem 16(b) | `entropy` | Upper bound on a dyad log likelihood by comparison with a trial probability vector. |
| Theorem 16(c) | `likelihoodUpper` | Bound for arbitrary positive fitted parameters given a feasible margin law. |
| Lemma 19(a) | `poissonMean` | Convergence, normalization and the logarithmic size-bias formula for the Poisson series. |
| Lemma 19(b) | `projected` | The optimal linear correction to the variance. |
| Lemma 20(a) | `endpoints` | Rational comparisons given bounds on the Poisson means. |
| Lemma 20(b) | `poissonEndpoints` | Values of the mean deviance at 9/20 and 1/2 on opposite sides of one. |
| Lemma 21(a) | `poissonSlope` | Differentiability and strict decrease of the weighted derivative of the normalized bias. |
| Lemma 21(b) | `poissonUnique` | Unique crossing of level one, positive derivative there and strict signs on each side. |
| Lemma 22(a) | `poissonVanish` | Reciprocal bound and decay of the normalized bias. |
| Lemma 22(b) | `poissonExpansion` | For every positive d the errors of the leading bias and derivative terms are bounded by 2/d² and 8/d³. |
| Lemma 24(a) | `tangent` | Deviance bound from the logarithm tangent. |
| Lemma 24(b) | `deviation` | Falling factorial calculation for the squared bound. |
| Lemma 24(c) | `mismatch` | Variance exclusion using the factorial moment estimate. |
| Lemma 24(d) | `poissonMismatch` | Convergence and a strict upper bound of two for the Poisson deviance variance on the bracketing interval. |
| Theorem 26 | `transfer` | Distribution comparison for nonnegative weights with explicit tail and approximation errors. |
| Theorem 27(a) | `normalDistance` | Midpoint lower bound and uniform upper bound for shifted normal approximations. |
| Theorem 27(b) | `normalThreshold` | Equivalence of a vanishing shift and uniform convergence of the difference under the stated approximations. |
| Lemma 29(a) | `logBracket` | Two-sided bounds on log(1+x) for nonnegative x. |
| Lemma 29(b) | `correction` | Uniform second-order error for the loopless dyad log partition. |
| Lemma 31 | `collisionGain` | Centered gain when receiver counts are at most two. |
| Finite likelihood bound | `finiteGain` | A constant sender fit controls the gain uniformly over all observed graphs. |
| Mean degree formula | `degreeFormula` | Each off-diagonal marginal follows by summing the dyad masses. |
| Mean degree comparison | `degreeComparison` | Expected degree is comparable to the odds sum and admits a second-order error bound. |
| Deviance remainder | `devianceTaylor` | Global remainder and quadratic bounds apply to every nonnegative count. |
| Variance limits | `varianceLimits` | Poisson deviance has positive, continuous variance tending to two. |
| Reference limit | `chiNormal` | The centered sum of independent Gaussian squares converges uniformly to its normal reference. |
| Independent column limit | `independentNormal` | The centered independent column deviances obey a triangular central limit theorem. |
| Positive degree limit | `receiverNormal` | On subsequences bounded away from zero the array estimates imply the normal comparison with the Poisson center and limiting variance. |
| Vanishing degree limit | `vanishingDegree` | The likelihood gain divided by network size vanishes in probability along subsequences of vanishing degree. |
| Main theorem under the array estimates | `receiverThreshold` | The chi-square approximation is valid precisely beyond square root mean degree, given the score and coupling estimates. |
| Theorem A under the array estimates | `criticalLaw` | At every positive critical scale the score and coupling estimates give the displaced normal limit and the exact limiting Kolmogorov distance. |
| Lemma 17 | `balanceForbidden` | Simultaneous swaps move forbidden mass off the excluded positions while controlling relative errors. |
| Lemma 18 | `fixedMutual` | The Poisson approximation has a deterministic error controlled by the largest margin and the mutual count. |
| Lemma 11 | `poissonCoupling` | The graph and a square of independent Poisson cells have a joint law with expected total discrepancy of order at most d + d². |
| Coupled likelihood estimate | `sparseEstimate` | The full-square coupling gives the likelihood approximation at small degrees. |
| Main theorem under the score estimates | `graphThreshold` | Under the dense score estimates the true null law has chi-square calibration precisely above square root mean degree. |
| Theorem A under the score estimates | `graphCritical` | The dense score estimates give the displaced normal comparison and the nonzero critical error. |
| Lemma 3 | `Cubic.cubicMoment` | Second moment of the weighted cubic form for independent blocks and a centered projection kernel. |
| Lemma 2 | `scoreCharacteristic` | Characteristic functions of the centered quadratic statistic and the reference agree to order d raised to the power −1/2 at each frequency. |
| Lemma 12 | `columnCentering` | The mean square of the centered column remainder is at most a constant times n over the square root of d. |
| Lemma 10 | `likelihoodExpansion` | Twice the difference of likelihood suprema agrees with the quadratic score plus the column remainder up to an error negligible on the square root scale. |
| Corollary 28 | `scoreBounds` | Joint availability of the score, centering and expansion estimates above the logarithmic cutoff. These are the inputs to the corollary. |
| Main theorem | `wilksCriterion` | For the graph law, convergence to the chi-square reference in Kolmogorov distance is equivalent to expected mean degree growing faster than the square root of n. |
| Theorem A | `criticalWindow` | At positive finite critical scales the standardized statistic converges to the shifted normal in Kolmogorov distance. The distance to the chi-square law has the stated positive limit. |
| Lemma 19 | `projectedMoments` | The covariance with the Poisson count is d times the derivative of the mean deviance. The residual variance is strictly positive. |
| Lemma 23 | `projectedLimits` | Continuity of the derivative and the projected variance, the limiting variance at infinity and the leading asymptotics at zero. |
| Theorem 25 | `poissonKnownNormal` | Central limit at vanishing d with diverging expected total. The independent column limit covers positive and infinite limiting d. |
| Theorem 25 | `poissonProjectedNormal` | Central limit for the residual along any subsequence with finite limiting d and diverging expected number of pairs. |
| Lemma 30 | `isolateCorrection` | Uniform error bound for the unit correction at large total and low incidence excess. |
| Lemma 32 | `matchingLimit` | The fitted-mean correction converges uniformly over directed matchings of each fixed size. |
| Theorem B | `knownCriterion` | The normal calibration at the true sum of odds holds exactly when nd tends to infinity. |
| Theorem B | `pluginCriterion` | The fitted calibration with projected variance holds exactly when nd² tends to infinity. |
| Theorem C | `collisionLaw` | When nd diverges and nd² has a finite limit, the centered gain has the translated Poisson limit including the unit correction. |
| Theorem C | `matchingLaw` | When nd has a finite limit, the centered gain converges to the matching correction at a Poisson count. |
| Lemma 4 | `Dense.goodProbability` | Joint high probability bounds for the margins, mutual count and projection quantities. |
| Lemma 6 | `Dense.profile_bound` | Profile gain bound from trial probabilities with prescribed sufficient statistics. |
| Lemma 6 | `Dense.quadratic_bound` | Quadratic gain bound from the linearized residual. |
| Corollary 28 | `dense_reduction` | Likelihood reduction by the expansion and the second moment estimate. |
| Corollary 28 | `dense_normal` | Gaussian comparison for the reduced likelihood above the cutoff. |

## Dependencies and scope

The [paper routes](paper_routes.tsv) list explicit proof references for numbered results. The [route differences](route_differences.tsv) identify the places where the library uses a separate calculation or a result inside a cited proof. The [audit](../lean/scripts/Audit.lean) writes the Lean dependency graph in `.lake/route_deps.tsv`. The theorem labels in the source link the graph with the manuscript. The main theorem, lettered extensions and equation references are identified in the table.

The finite attainment argument, the integral interpretation of the bias and the discussion of rejection probabilities are manuscript arguments. The proof of the distribution results uses the suprema and the Poisson series. The coefficient of the Poisson bias, its derivative bound and the unique zero of the bias follow from the series. The exact empty-graph and vanishing-collision regimes enter the proofs of necessity.
