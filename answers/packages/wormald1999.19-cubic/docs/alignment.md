# Lean formalization

[Paper](paper.pdf) · [Challenge](../lean/palomar/LateClique/Challenge.lean) · [Solution](../lean/palomar/LateClique/Solution.lean) · [Comparator](../lean/palomar/LateClique/comparator.json) · [Proof dependencies](paper_routes.tsv)

## Results in the introduction

| Result | Proof | Lean declarations and scope |
| --- | --- | --- |
| Main theorem, cubic disconnection | Section 2 | `logarithmicLower` and `wormald` give the logarithmic lower bound and the divergence that contradicts Conjecture 6.1. |
| Theorem A, prescribed group | Section 3 | `prescribedLaw` gives the probability for a specified labeled target. |
| Theorem B, disconnection law | Section 4 | `disconnectionLaw` gives the probabilities and the typical split, with and without conditioning on regularity. |
| Theorem C, edge order | Section 5 | `historyLaw` gives the joint limit for a fixed target. `disconnectedHistoryLaw` reconstructs the law at a random clique location. |
| Theorem D, last edges | Section 6 | `cubicConstant`, `cubicMedian` and `finalSpanLaw` give the numerical bounds, the median and the divergence of the mean. |

## The process and its events

The [state](../lean/LateClique/Process.lean) is a binary relation on a finite vertex type. The initial graph has no edges. `options` enumerates all ordered pairs of distinct active vertices without an edge. Both orientations give the same `link`. The recursion `run` takes the arithmetic mean of its successor payoffs. When the list is empty the state persists. `process` takes the terminal expectation of an indicator. Simple graphs and the degree bound are preserved by the transitions.

[Disconnection](../lean/LateClique/DisconnectionDefs.lean) is a nonempty proper cut with no edge. `onePiece` tests connectivity on a nonempty induced set by requiring an edge across every nontrivial split. The [clique event](../lean/LateClique/SmallDefs.lean) specifies the isolated set, all of its internal edges and regularity on its complement. `rareShape` divides the probability of the leading shape by that of disconnection. `rareRegularShape` conditions on both regularity and disconnection.

For limits requiring even $dn$, [`evenOrders`](../lean/LateClique/ComponentDefs.lean) intersects the filter at infinity with this parity class. The sequence $2n$ witnesses nontriviality for every $d$. When using `Fin k ⊕ Fin m`, $m$ counts exterior vertices and the order is $m+k$. A regular target has even $dk$. For a deficient clique, the exterior parity alone is prescribed. Quotients represent conditional probabilities on positive denominators. The logarithmic lower bounds, the disconnection asymptotics and the conditioned exterior law give eventual positivity where needed.

[`Target`](../lean/LateClique/TailDefs.lean) uses one increasing pair for each edge of a regular labelled graph. `full_target` constructs the clique example for every $d$. The [terminal state](../lean/LateClique/StateDefs.lean) specifies the target edges still missing, the separated sides, and an independent exterior active set with unit residual degrees. The [exposure functions](../lean/LateClique/ExposureDefs.lean) keep the remaining budget as an argument of the payoff. `observe` stops before an overshoot, while `track` keeps subtracting the predictable increments. `ratio` uses twice the active count divided by the number of ordered choices.

The [moment definitions](../lean/LateClique/MomentDefs.lean) use falling factorials of counts of distinct separated subsets isomorphic to the specified connected types. A bijection from the listed copies onto the target labels specifies the disjoint union. Its target has positive total size. Multiplicities of zero are allowed. The [outside law](../lean/LateClique/OutsideDefs.lean) subtracts the maximum order of a connected induced set from $n$. On the event that this difference equals $k$ and $n\ge4k$, the remaining set is unique. Dividing the number of realizing injections by $k!$ gives its uniformly labelled distribution.

## Histories and timing

The [history recursion](../lean/LateClique/HistoryDefs.lean) records accepted edges as unordered pairs in chronological order. After a stop the list stays fixed. On the event `realizes d E`, `readHistory` separates the exterior list from the internal schedule. An internal rank is the number of later exterior edges. [Insertion](../lean/LateClique/Reinsert.lean) preserves the order of ties. A rank greater than the length of an independent exterior run places its edge before that run.

The [schedule law](../lean/LateClique/ScheduleMass.lean) assigns mass to every admissible ordered list. The expectation `markedMean` divided by the probability of `realizes d E` represents conditioning on a prescribed isolated graph and a regular finish. The comparison `independentMean` averages against the schedule and an unconditioned exterior run. Total variation means the difference tends to zero for every family of tests taking values in $[0,1]$, including ones that depend on $m$. For Theorem 29, `uniformSites` averages the reconstructed word over all sets of size $d+1$.

The [timing event](../lean/LateClique/TimingDefs.lean) tests for at least one clique with first rank at most $j$. When several cliques occur, $B_*$ is the minimum of their ranks. The event is false if no clique occurs. For a clique of size $s=d+1$ the shortest final segment has length $T_n=\binom{s}{2}+B_*$ on clique existence. [Corollary 36](../lean/LateClique/FinalSpan.lean) assigns zero to $T_n$ on the complementary event, so absence cannot inflate the mean. Its median test uses strict tail probabilities at eight and nine.

## Results

The declarations below are in the namespace `LateClique`. The Solution has matching declarations in `LateCliqueChallenge`.

| Statement | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | [`terminal`](../lean/LateClique/Run.lean) | The deterministic edge bound suffices to run the process to termination. |
| Lemma 2 | [`completion`](../lean/LateClique/Completion.lean) | A partial graph with large even deficit admits a regular completion. |
| Lemma 3 | [`reservation`](../lean/LateClique/Reservation.lean) | Probability of saturating an exterior set while leaving a fixed set untouched. |
| Corollary 4 | [`fixedFinish`](../lean/LateClique/Join.lean) | Lower bound for a prescribed regular subgraph and regular finish. |
| Proposition 5 | [`cliqueLower`](../lean/LateClique/Clique.lean) | Lower bound for a regular finish with a clique component. |
| Proposition 6 | [`logarithmicLower`](../lean/LateClique/Wormald.lean) | Joint and conditional lower bounds on the logarithmic scale. |
| Corollary 7 | [`wormald`](../lean/LateClique/Wormald.lean) | Divergence of the rescaled probability in Wormald's cubic conjecture. |
| Theorem 8 | [`prescribedLaw`](../lean/LateClique/ComponentLaw.lean) | Probability of a prescribed regular graph on a fixed isolated set with regular exterior. |
| Corollary 9 | [`componentMoments`](../lean/LateClique/ComponentMoments.lean) | Joint factorial moments of distinct connected regular component counts. |
| Proposition 10 | [`tinyLaw`](../lean/LateClique/ComponentLaw.lean) | Probability of a prescribed deficient clique with regular exterior. |
| Lemma 11 | [`exposureMean`](../lean/LateClique/Exposure.lean) | Expected Poisson mass for the stopped discrete exposure. |
| Lemma 12 | [`exposureTail`](../lean/LateClique/Exposure.lean) | Exponential lower deviation bound for the stopped mass. |
| Corollary 13 | [`rapidExposure`](../lean/LateClique/Track.lean) | Lower tail of the exposure at a fixed index. |
| Proposition 14 | [`clockLaw`](../lean/LateClique/ClockLaw.lean) | Joint concentration of exposure and the configuration of the active vertices. |
| Corollary 15 | [`finishLaw`](../lean/LateClique/ExactStage.lean) | A regular finish has probability tending to one for even total capacity. |
| Proposition 16 | [`cutBound`](../lean/LateClique/Isolation.lean) | A uniform bound for a prescribed cut with a small side. |
| Lemma 17 | [`tailProcess`](../lean/LateClique/Identification.lean) | Identification of the terminal recurrence with the success probability from a specified state. |
| Proposition 18 | [`tailLaw`](../lean/LateClique/TailLaw.lean) | Convergence, positivity and rational error bounds for the terminal recurrence. |
| Corollary 19 | [`cliqueLimit`](../lean/LateClique/TailLaw.lean) | Strict factorial lower bound for the limiting clique constant. |
| Proposition 20 | [`tailLower`](../lean/LateClique/Correction.lean) | A strict lower bound including the contribution from one internal transition. |
| Lemma 21 | [`smallProcess`](../lean/LateClique/SmallProcess.lean) | Exact product for a deficient clique and a regular exterior. |
| Corollary 22 | [`smallLimit`](../lean/LateClique/SmallLimit.lean) | Scaled limit of the deficient clique product. |
| Corollary 23 | [`smallLower`](../lean/LateClique/SmallLower.lean) | Lower bound for disconnection with a deficient clique. |
| Theorem 24 | [`disconnectionLaw`](../lean/LateClique/Disconnection.lean) | Disconnection probabilities and the typical disconnection in each parity class and under regularity. |
| Proposition 25 | [`macroscopic`](../lean/LateClique/Macro.lean) | Exponential exclusion of a cut with both sides of positive density. |
| Theorem 26 | [`outsideLaw`](../lean/LateClique/OutsideLaw.lean) | Labelled shape probabilities and both the point and tail probabilities of the mass outside the largest component. |
| Corollary 27 | [`conditionedOutside`](../lean/LateClique/OutsideConditional.lean) | Labelled shape given a regular finish and at least k vertices outside the largest component. |
| Theorem 28 | [`historyLaw`](../lean/LateClique/HistoryLimit.lean) | Joint total variation law of the internal ranks and the entire exterior edge list for a prescribed isolated regular graph. |
| Theorem 29 | [`disconnectedHistoryLaw`](../lean/LateClique/HistoryLaw.lean) | Total variation reconstruction of the full edge list conditional on disconnection and regularity. |
| Proposition 30 | [`scheduleLaw`](../lean/LateClique/ScheduleMass.lean) | Positive masses, normalization and first-rank distribution of the insertion schedule. |
| Proposition 31 | [`rankTail`](../lean/LateClique/RankAsymptotic.lean) | Reciprocal tail of the limiting first rank and divergence of its mean. |
| Corollary 32 | [`meanRank`](../lean/LateClique/HistoryLaw.lean) | Divergence of the first-rank expectation for a prescribed isolated regular graph. |
| Corollary 33 | [`cliqueTiming`](../lean/LateClique/TimingLaw.lean) | Limiting distribution of the first rank of a clique given disconnection and regularity. |
| Proposition 34 | [`cubicConstant`](../lean/LateClique/CubicConstant.lean) | A rational enclosure of the limiting cubic disconnection constant. |
| Corollary 35 | [`cubicMedian`](../lean/LateClique/TimingLaw.lean) | Cubic first-rank probabilities on either side of the median and the probability of a final clique block. |
| Corollary 36 | [`finalSpanLaw`](../lean/LateClique/FinalSpan.lean) | Divergent mean of the shortest final segment containing a clique and the eventual cubic median of nine. |

The auxiliary comparison statements `eligible`, `hazard`, `cutoff`, `lower`, `separation`, `generator`, `switchBound` and `tailLimit` are analytic estimates under their displayed hypotheses. The disproof of the cubic conjecture uses the discrete graph argument in `wormald`. The proof of `disconnectionLaw` includes the exposure, cut, transfer and terminal estimates. Prior results on threshold behavior and cycle counts provide context in the article.

## Numerical scope

`tailLaw` and `tailLower` bound the limiting constants at finite truncations. The [adjoint calculation](../checks/adjoint.py) constructs polynomial bounds, verifies the displayed integer totals, compares the coefficients with the [certificate](../lean/LateClique/NumericCertificate.lean) and checks the boundary by direct rational recursion. Lean verifies the inequality for every later index, the rounded calculation through the cutoff, the limiting $C_3$ enclosure and the bounds used to locate the median.

[Order enumeration](../checks/schedules.py) tests the joint law of terminal ranks and exterior matchings, the case of competing cliques at order eight and the cubic timing probabilities. [Finite recursion](../checks/tail.py) computes the cubic separated-clique probability and its reservation lower bound. The [outward rounding calculation](../checks/bounds.py) uses exact fractions for the final upper and lower formulas. Its higher-degree decimal intervals, the cubic component ratios and the classification of order-six cubic graphs are outside the Lean proofs.
