# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Entrance/Challenge.lean) · [Solution](../lean/palomar/Entrance/Solution.lean) · [Comparator](../lean/palomar/Entrance/comparator.json)

The main theorem is `entranceCriterion`. It constructs a measurable sequence of all the Brownian excursion lengths, in decreasing order with multiplicity, and proves the equivalence for every input array. The statement `rankedCriterion` permits any measurable realization of those lengths. Theorem A is `markedCriterion`. Corollary 18 and `sharedCriterion` let any input satisfying the conditions supply the reference law.

## Model and topology

In `GraphArray` the rows are finite and nonempty, with strictly positive weights and parameter. The probabilities that given sets of edges are absent specify the law on the finite space of simple graphs. The component vector `masses` is sorted and padded by zeros. The law `MassLimit` uses all bounded continuous tests in the norm topology of `MassSpace`, the real sequence space $\ell^2$.

In the clock experiment the scaled vertex weights are $q x_i$. Arrivals through time $u$ include those at equality. The clock laws give zero probability to arrivals at service endpoints. The marked criterion uses convergence of the mass distribution functions at positive times. The reference law is atomless and both variables are nonnegative. The conditional marking kernel on an infinite sequence acts on bounded Lipschitz tests by taking the limit over finite prefixes.

## Proofs

The statements in the table use names in `Entrance`. The [formalization metadata](../lean/palomar/Entrance/formalization.yaml) lists the corresponding comparator targets in `EntranceChallenge`. The library audit covers the intermediate steps in the table, including the sampling argument in `Forward`. The hypotheses on clock laws, path estimates and convergence of the suprema are discharged in the proofs of the criteria.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem A | `markedCriterion` | Equivalence of the entrance conditions and convergence of marked distribution functions at a single positive intensity on the graph model. |
| Main theorem | `Forward.recover` | Construction of a measurable ranked limit with the law specified by the sampling identity. |
| Brownian motion in Section 1.1 | `Wiener.existsWiener` | Construction of a measurable continuous Brownian motion by dyadic approximation. |
| Main theorem | `entranceCriterion` | Existence of the measurable ranked excursion vector on every Brownian space and the equivalence for every input array. |
| Main theorem | `rankedCriterion` | The same equivalence for any measurable realization of the ordered excursion lengths with multiplicity. |
| Lemma 1 | `markContinuity` | The conditional expectation of a bounded Lipschitz test is continuous in the square-summable input. |
| Lemma 1 | `markComponents` | Independent vertex marking induces the component marking kernel given the graph. |
| Lemma 1 | `massTransfer` | A common weak limit of ranked masses transfers convergence of marked distribution functions at continuity points. |
| Lemma 2 | `queueIdentity` | The fixed horizon is the least time the path reaches the specified level. This part works for arbitrary real clock times. |
| Lemma 2 | `queueCrossing` | The stationary horizon tests the running supremum when arrivals avoid service endpoints. |
| Lemma 3 | `markedSubsetLaw` | The reached set and the queue subset have identical finite probabilities. |
| Lemma 3 | `graphQueue` | The marked mass distribution is the distribution of the queue horizon less the initial service time. |
| Lemma 3 | `supremumCDF` | Exact shifted marked CDF from the product of the exponential distributions. |
| Lemma 4 | `normalTailShape` | Gaussian tail monotonicity and convexity on the nonnegative half-line. |
| Lemma 4 | `millsLimit` | Equivalent for the upper tail of a standard normal variable. |
| Lemma 4 | `normalShift` | Small-time equivalent for a Gaussian terminal probability at a moving boundary. |
| Lemma 4 | `reflectionLimit` | The reflection bounds give the crossing equivalent, including its prefactor. |
| Lemma 4 | `terminalTest` | The terminal Gaussian probability gives the early crossing lower bound. |
| Lemma 4 | `survivalTestBound` | A drift shift on the terminal strip gives the cubic survival lower bound. |
| Lemma 4 | `wienerLaw` | Gaussian, reflection, survival, support and continuity properties of the reference path. |
| Lemma 5 | `queueBounds` | Bounds on either tail of the observed CDF from clock subset laws. |
| Lemma 5 | `trialIdentity` | Product formula for the moment generating function of a finite Bernoulli sum. |
| Lemma 5 | `truncationBound` | A lower bound for the small-mass probability gives an upper bound on the input truncated at the inverse square of the observation parameter. |
| Lemma 5 | `splitMoment` | Exponential moment bound by splitting the input weights at that cutoff. |
| Proposition 6 | `escapeTime` | The early and late tail tests imply divergence of the graph parameter. |
| Proposition 6 | `escapeFromObservation` | Tail bounds derived from the observed CDF and Brownian estimates imply divergence of the graph parameter. |
| Proposition 6 | `shiftedCDF` | Convergence of monotone distribution functions at times shifted by the vanishing service time. |
| Lemma 7 | `curvature` | The second difference dominates the truncated sum of cubes. |
| Lemma 7 | `driftTest` | A low point in the middle interval and a lower bound at the right endpoint control the truncated sum and the drift. |
| Lemma 7 | `scaleBound` | The truncated sum bounds the full cubic sum and the residual drift error. |
| Lemma 8 | `signMaximum` | Signed partial sums over initial segments in a fixed order satisfy the second moment bound. |
| Lemma 8 | `clockEstimate` | Independent exponential clocks with no service ties admit the fluctuation constant 128. |
| Proposition 9 | `levelScale` | Positive probabilities of the two crossing events and a uniform second moment bound control the truncated cubic sum and the mean. |
| Proposition 9 | `compactBounds` | The uniform clock bound and passage estimates give a bound on the residual drift and the scaled cubic sum. |
| Proposition 9 | `extractWeights` | Every bounded sequence of scaled inputs has a subsequence with a profile including all ordered weight limits and the cubic budget. |
| Lemma 10 | `driverPaths` | A version of the clock process with the path, moment, independence and comparison properties. |
| Theorem 11 | `profileSupremum` | Weak convergence of each compact-interval supremum under a convergent profile, including zero limiting variance. |
| Theorem 11 | `universalProfiles` | Realization of every profile on a space with independent clocks and Brownian motion and proof of supremum convergence there. |
| Corollary 12 | `referenceObservation` | Weak convergence of the suprema at a continuity level gives the marked CDF limit. |
| Corollary 12 | `scaledProfile` | The entrance conditions give diverging graph parameters and the pure Brownian profile. |
| Corollary 12 | `uniformExample` | A deterministic reference array with cubic row size and equal weights, valid at every real critical shift. |
| Corollary 12 | `scaledReference` | The running suprema converge for a scaled array. |
| Corollary 12 | `markedExcursions` | The marking kernel on the ranked Brownian excursion lengths gives the first passage law on bounded Lipschitz tests. |
| Lemma 13 | `jumpTransform` | One-sided exponential moment estimate for a finite compensated clock sum. |
| Lemma 13 | `subquadratic` | The exponential penalty for cube-summable clocks is subquadratic. |
| Lemma 13 | `prefixUpper` | Upper bound on the limiting crossing probability from the exponential tests on prefixes. |
| Lemma 13 | `prefixMaximum` | Upper bound on the crossing probability for the finite compensated prefix with independent Brownian motion. |
| Lemma 14 | `varianceRate` | Upper and lower exponential rates identify the Brownian variance. |
| Lemma 14 | `gaussianLower` | The terminal lower bound gives the exponential rate needed in the variance comparison. |
| Lemma 15 | `clippedJensen` | Jensen bound after clipping the lower tail of a centered error with specified moment bounds. |
| Lemma 15 | `shortBudget` | The terminal comparison on no early prefix arrivals bounds all prefix square sums. |
| Proposition 16 | `driftAtLevel` | The leading coefficient at the fixed level identifies the remaining drift. |
| Proposition 16 | `identifyAtLevel` | A positive probability of a strict late crossing rules out a persistent jump. |
| Proposition 16 | `identifyProfile` | Strict and weak passage comparisons force unit Brownian variance, no persistent weights and the specified drift. |
| Proposition 16 | `processComparisons` | From the moment, independence, support and maximal estimates to the passage comparisons used for identification. |
| Proposition 17 | `inputLimits` | Algebraic conversion from residual drift, scaled cubic and maximum weight when the parameter diverges. |
| Proposition 17 | `arrayConverse` | Reduction to the clock, reference and limiting path estimates, for arbitrary positive finite rows. |
| Proposition 17 | `graphConverse` | Reduction using the independent edge law and clock estimates. |
| Proposition 17 | `graphNecessity` | The graph converse with the clock fluctuation estimate supplied by the finite construction. |
| Proposition 17 | `weakCrossing` | Weak convergence gives lower bounds for strict crossings and upper bounds for weak crossings. |
| Proposition 17 | `profilePassage` | Transfer from convergent profile suprema to the strict and weak crossing inequalities. |
| Proposition 17 | `singleMarkConverse` | The fixed-intensity converse under the Brownian estimates and convergence of the profile suprema with the required process estimates. |
| Proposition 17 | `driverMarkConverse` | The marked converse given convergence to Brownian and clock processes with the reference crossing law. |
| Corollary 18 | `massConverse` | Conditional common-limit implication using a reference observation and the clock and path estimates. |
| Corollary 18 | `massNecessity` | Common-limit transfer with the clock estimate supplied by the finite construction. |
| Corollary 18 | `componentConverse` | Common-limit implication under reference and profile supremum hypotheses. |
| Corollary 18 | `driverComponentConverse` | Common-limit implication given convergence to the Brownian and clock processes. |
| Corollary 18 | `commonLimit` | Transfer of the entrance conditions across a common ranked mass limit by observing at intensity one. |
| Corollary 18 | `sharedCriterion` | Two-sided characterization using any limiting law of a reference array satisfying the conditions. |
| Lemma 19 | `Forward.jointMark` | Simultaneous marking identity for any finite list of positive rates. |
| Lemma 20 | `Forward.jointPassage` | Joint convergence of the queue readings for any finite list of positive rates. |
| Lemma 21 | `Forward.sortCost` | Error bound for sampling and sorting. |
| Lemma 21 | `Forward.sort_cost_strong` | The squared distance between sorted masses and sorted bins is bounded by the missed squares and the ordered collisions. |
| Lemma 22 | `Forward.Estimates.sampleRisk` | Control of the error from bins by the last marked mass reading and deterministic grid parameters. |
| Lemma 23 | `Forward.regularBase` | Strict separation from the running maximum on the interior of each plateau and growth estimates. |
| Lemma 24 | `Forward.sampleLimit` | An almost sure limit of sampled and sorted increments on the chosen grids. |
| Lemma 24 | `Forward.mass_from_samples` | Approximation of a bounded Lipschitz test of the ranked vector by its value on a sample. |
| Lemma 24 | `Forward.scheme_exists` | Selection of horizons and meshes with summable errors from the sublinear terminal readings. |
| Lemma 25 | `Forward.sampleExcursions` | Identification of the limiting sequence on every regular path, preserving the multiplicity of excursion lengths. |
| Auxiliary comparison of mean suprema | `squareBudget` | A bound at all late times on the contribution of each finite prefix implies a square summability bound. Independent of the fixed-level proof. |
| Auxiliary comparison of mean suprema | `identify` | An integral comparison of running suprema on a measure space. Equality of their means and a positive event of late maxima exclude residual slope and jumps. Independent of the fixed-level proof. |

## Dependencies

[Manuscript dependencies](paper_routes.tsv) record the citations inside the proofs. [Differences in proof order and grouping](route_differences.tsv) describe the direct calls in Lean. For instance, `scaledReference` supplies the first assertion of Corollary 12. Its proof uses the profile limit. The excursion identity `markedExcursions` uses the equal-weight array, the joint readings and the ranked limit. Only the first assertion enters the proof of that limit.

For the forward implication, the formal proof uses the nesting argument of Section 3. It controls the error of passage times on a common grid using the marginal limits. Uniform grids suffice for the characteristic functions. The unequal-grid calculation, the interpretation of deletion and the rescaled boundary example are in the paper. The comparison of mean suprema and the square-summability test for long time intervals are independent auxiliary results.
