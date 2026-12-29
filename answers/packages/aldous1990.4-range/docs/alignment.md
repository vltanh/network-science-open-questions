# Lean formalization

[Paper](paper.pdf) · [Challenge](../lean/palomar/RangeTail/Challenge.lean) · [Solution](../lean/palomar/RangeTail/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Results in the introduction

| Result | Proof | Lean declarations and scope |
| --- | --- | --- |
| Main theorem, symmetric chains | Section 2 | `symmetricRange` bounds all prefixes up to an arbitrary finite horizon. `relativeCaps` supplies the cutoff argument. |
| Theorem A, reversibility | Section 3 | `aldous` allows restarts. `graphRange` treats graph walks and `rareStart` constructs the exceptional start. |
| Theorem B, repeat visits | Section 4 | `concaveRange` quantifies over the reward and the time on a common event. |
| Theorem C, state-dependent rewards | Section 5 | `rewardUpper` and `iidRewardLower` give the upper and lower bounds for a fixed family of rewards. |
| Theorem D, fast coverage | Section 6 | `fastestCover`, `cycleCover` and `coverRigidity` give the probability bound, the cycle example and the transition structure at equality. |

## Probability model

A finite state type `V` has size $n$. A finite sample type carries a nonnegative mass function summing to one. In [Walk.lean](../lean/RangeTail/Walk.lean), `Known X j` means determined by the observations at indices strictly below $j$. The structure `Walk` assumes detailed balance, probability laws for each transition row and the stationary vector, and the conditional distribution of each observation tested against all real functions of its prefix. At index zero and at prescribed restart indices this distribution is the stationary vector. All other observations use the preceding state and the same transition matrix. These tests determine all word probabilities by induction.

[Words.lean](../lean/RangeTail/Words.lean) defines the path mass as the product of the initial and transition probabilities. [WordLaw.lean](../lean/RangeTail/WordLaw.lean) derives the conditional laws for this space. A prefix of length $m$ includes $X_0$ through $X_{m-1}$. The range is the cardinality of their image. Simple random walk holds at isolated vertices. The general result allows stationary weights equal to zero. The nonstationary initial laws in the paper apply to walks without restarts.

For $Z$ Poisson of mean $s$, `cdf k s` is $\Pr(Z<k)$ and `poissonCap k s` is $\mathbb E\min(k,Z)$, expressed by finite sums. The lemma `poissonCap_censored` gives the usual expectation from the mass function censored at $k$. The declaration `gap` subtracts the tangent of that mean at a prescribed point from the observed capped count. Both entropy and reward theorems use finite sample spaces. Absolute continuity handles zero masses in the entropy formula.

## Correspondence

Each row names a declaration in the `RangeTail` namespace. In the Challenge and Solution the corresponding name has prefix `RangeTailChallenge`, with the name `reverse_identity` for the suffix identity.

| Statement | Declaration | Interpretation |
| --- | --- | --- |
| Theorem 1 | [`poissonTangent`](../lean/RangeTail/Tangent.lean) | Fixed local caps, tangency points and weights are arbitrary. Constants depend on the margin and observation budget. |
| Lemma 2 | [`delayed_tail`](../lean/RangeTail/Delayed.lean) | Mean conditions are tested against nonnegative functions of the increment history up to the delay. |
| Lemma 3 | [`charge_sum`](../lean/RangeTail/Marks.lean) | Across the specified lags, each earlier index pays for at most the cap on marked returns. |
| Lemma 4 | [`Forecast.reverse_identity`](../lean/RangeTail/Forecast.lean) | The reverse identity holds against all suffix functions, including windows with restarts. |
| Lemma 5 | [`potential`](../lean/RangeTail/Potential.lean) | A pathwise inequality charges shortfall, approximation error, lag and a weighted sum of prediction errors. |
| Lemma 6 | [`budget_cover`](../lean/RangeTail/Rounding.lean) | A short histogram approximates the pathwise total in the sum of absolute errors. |
| Lemma 7 | [`cover_bound`](../lean/RangeTail/Rounding.lean) | Geometric weights bound the cardinality of the histogram family. |
| Lemma 8 | [`scales`](../lean/RangeTail/Scales.lean) | The lag thresholds have enough total mass for marked returns and satisfy the bound on histogram counts. |
| Lemma 9 | [`gap_large`](../lean/RangeTail/Poisson.lean) | The excess above any tangent is a small fraction of the realized count for sufficiently large caps. |
| Corollary 10 | [`commonCap`](../lean/RangeTail/Range.lean) | The additive comparison holds simultaneously over all prefixes of a linear horizon and all common caps. |
| Proposition 11 | [`relativeCaps`](../lean/RangeTail/Relative.lean) | The relative comparison holds simultaneously over all common caps on an arbitrary finite horizon. |
| Theorem 12 | [`aldous`](../lean/RangeTail/Relative.lean) | The range counts the initial visit and every distinct observation by the chosen prefix. |
| Corollary 13 | [`dominatedRange`](../lean/RangeTail/Starts.lean) | A bounded initial likelihood ratio suffices for a single walk. |
| Corollary 14 | [`symmetricRange`](../lean/RangeTail/Starts.lean) | Any initial law is allowed for a symmetric stochastic matrix. |
| Corollary 15 | [`graphRange`](../lean/RangeTail/Starts.lean) | Any initial law is allowed for a simple graph, with holding at isolated vertices. |
| Proposition 16 | [`rareStart`](../lean/RangeTail/Rare.lean) | A biased path has a rare endpoint from which almost certain full coverage is possible in a linear budget. |
| Theorem 17 | [`concaveRange`](../lean/RangeTail/Concave.lean) | Each path in the good event satisfies the inequality for every prefix and every nondecreasing concave sequence starting at zero. |
| Theorem 18 | [`poissonComparison`](../lean/RangeTail/Entropy.lean) | The changed law need only be absolutely continuous with bounded relative entropy. Poisson means are computed under that law. |
| Theorem 19 | [`rewardUpper`](../lean/RangeTail/Entropy.lean) | The bad event exceeds every feasible Poisson allocation by the margin. |
| Theorem 20 | [`iidRewardLower`](../lean/RangeTail/Independent.lean) | Independent observations have a Gaussian lower tail relative to their Poisson allocation. |
| Proposition 21 | [`iidLowerTail`](../lean/RangeTail/Sharp.lean) | Independent uniform draws achieve the range profile with a Gaussian lower tail. |
| Theorem 22 | [`targetCover`](../lean/RangeTail/FastCover.lean) | A discount on departures controls the probability of visiting a prescribed set within a given number of observations. |
| Corollary 23 | [`fastestCover`](../lean/RangeTail/FastCover.lean) | The full-coverage bound at the minimum number of observations is a power of one half. |
| Corollary 24 | [`graphCover`](../lean/RangeTail/FastCover.lean) | For a simple random walk the bound holds from any initial law with a loss at most the square of the order. |
| Proposition 25 | [`cycleCover`](../lean/RangeTail/Cycle.lean) | Stationary simple random walk on a cycle of order at least three attains the fastest-coverage bound. |
| Theorem 26 | [`coverStability`](../lean/RangeTail/Stability.lean) | The distribution of the first transition bounds the squared probability of complete coverage in the minimum time. |
| Corollary 27 | [`coverRigidity`](../lean/RangeTail/Rigidity.lean) | Equality forces full support, uniform stationary weights, connectivity and transition probability one half on each edge, without loops. |
| Word probabilities | [`wordWalk`](../lean/RangeTail/WordLaw.lean) | The product mass on finite words induces the stated transition law, including deterministic restarts. |
| Initial state | [`aldousStart`](../lean/RangeTail/Relative.lean) | Conditioning at a specified first state costs its reciprocal stationary mass. |
| Uniform stationary law | [`aldousSymmetric`](../lean/RangeTail/Relative.lean) | A fixed start of the uniform stationary walk obeys the range inequality. |
| Concave decomposition | [`capDecomposition`](../lean/RangeTail/Independent.lean) | Every normalized nondecreasing concave sequence admits a finite cap mixture after truncation. |

## Quantifiers and proof scope

The time-uniform statements quantify over arbitrary finite horizons with constants independent of the horizon. The proof of `relative_height` gives a deterministic linear cutoff beyond which violations are impossible. In particular, the assertion about all observation times is decided on a finite prefix. The arbitrary-start range corollaries use the explicit word law.

The concave comparison uses the finite tail sum for the expectation of the reward at a Poisson count truncated at $m$. Its event quantifies over all rewards and all prefixes. State-dependent rewards in `rewardUpper` are fixed before sampling. Its event uses a universal quantifier over feasible allocations, which agrees with exceeding the maximum by continuity and compactness. The statements about optimizers and several prescribed starts follow in the text by choosing the independent law and by multiplying likelihood ratios, respectively. The project contains no construction of a probability measure on infinite paths.

The direct comparison in [Tangent.lean](../lean/RangeTail/Tangent.lean) uses [Bridge.lean](../lean/RangeTail/Bridge.lean) for reversal from the one-step law, [Reverse.lean](../lean/RangeTail/Reverse.lean) for the marked returns and [Forward.lean](../lean/RangeTail/Forward.lean) for the simultaneous estimate over budgets. No cover-time result enters the proof. The auxiliary estimates on stopped survival products, thinning and flow in the comparator are separate from the Poisson argument. The independent sampling bound uses the bounded-increment estimate in [Tail.lean](../lean/RangeTail/Tail.lean).

The fast coverage statements concern a single walk without restarts. The proof in [FastTilt.lean](../lean/RangeTail/FastTilt.lean) applies a normalized product in both time directions. The target may be empty, and the parameter $x$ can be zero. In the equality case the statement gives the transition support in terms of reachability and the values of the nonzero entries. Identifying that graph as a cycle uses the elementary classification of finite connected graphs of degree two. Optimizing the parameter and taking the asymptotic rate are consequences in the text.

[Audit.lean](../lean/scripts/Audit.lean) checks the library declarations and the Solution against the allowed foundational axioms `propext`, `Classical.choice` and `Quot.sound`. The statement placeholders in Challenge are isolated from the proof imports. The [replay script](../checks/replay.py) compares fresh theorem exports, then checks the Solution in Lean, Nanoda and verified Con-Ron. These checks concern the formal statements. Their interpretation and the literature comparisons require mathematical review.
