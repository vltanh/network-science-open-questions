# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/LateClique/Challenge.lean) · [Solution](../lean/palomar/LateClique/Solution.lean) · [Comparator](../lean/palomar/LateClique/comparator.json) · [Proof dependencies](paper_routes.tsv)

## The process and its events

The [state](../lean/LateClique/Process.lean) is a binary relation on a finite vertex type. The initial graph has no edges. `options` enumerates all ordered pairs of distinct active vertices without an edge. Both orientations give the same `link`. The recursion `run` takes the arithmetic mean of its successor payoffs. When the list is empty the state persists. `process` takes the terminal expectation of an indicator. Simple graphs and the degree bound are preserved by the transitions.

[Disconnection](../lean/LateClique/DisconnectionDefs.lean) is a nonempty proper cut with no edge. `onePiece` tests connectivity on a nonempty induced set by requiring an edge across every nontrivial split. The [clique event](../lean/LateClique/SmallDefs.lean) specifies the isolated set, all of its internal edges and regularity on its complement. `rareShape` divides the probability of the leading shape by that of disconnection. `rareRegularShape` conditions on both regularity and disconnection.

For limits requiring even $dn$, [`evenOrders`](../lean/LateClique/ComponentDefs.lean) intersects the filter at infinity with this parity class. The sequence $2n$ witnesses nontriviality for every $d$. When using `Fin k ⊕ Fin m`, $m$ counts exterior vertices and the order is $m+k$. A regular target has even $dk$. For a deficient clique, the exterior parity alone is prescribed. Quotients represent conditional probabilities on positive denominators. The logarithmic lower bounds, the disconnection asymptotics and the conditioned exterior law give eventual positivity where needed.

[`Target`](../lean/LateClique/TailDefs.lean) uses one increasing pair for each edge of a regular labelled graph. `full_target` constructs the clique example for every $d$. The [terminal state](../lean/LateClique/StateDefs.lean) specifies the target edges still missing, the separated sides, and an independent exterior active set with unit residual degrees. The [exposure functions](../lean/LateClique/ExposureDefs.lean) keep the remaining budget as an argument of the payoff. `observe` stops before an overshoot, while `track` keeps subtracting the predictable increments. `ratio` uses twice the active count divided by the number of ordered choices.

The [moment definitions](../lean/LateClique/MomentDefs.lean) use falling factorials of counts of distinct separated subsets isomorphic to the specified connected types. A bijection from the listed copies onto the target labels specifies the disjoint union. Its target has positive total size. Multiplicities of zero are allowed. The [outside law](../lean/LateClique/OutsideDefs.lean) subtracts the maximum order of a connected induced set from $n$. On the event that this difference equals $k$ and $n\ge4k$, the remaining set is unique. Dividing the number of realizing injections by $k!$ gives its uniformly labelled distribution.

## Results

The declarations below are in the namespace `LateClique`. The Solution has matching declarations in `LateCliqueChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem A | [`disconnectionLaw`](../lean/LateClique/Disconnection.lean) | Disconnection probabilities and the typical disconnection in each parity class and under regularity. |
| Theorem B | [`prescribedLaw`](../lean/LateClique/ComponentLaw.lean) | Probability of a prescribed regular graph on a fixed isolated set with regular exterior. |
| Corollary 1 | [`componentMoments`](../lean/LateClique/ComponentMoments.lean) | Joint factorial moments of distinct connected regular component counts. |
| Proposition 2 | [`tinyLaw`](../lean/LateClique/ComponentLaw.lean) | Probability of a prescribed deficient clique with regular exterior. |
| Theorem C | [`outsideLaw`](../lean/LateClique/OutsideLaw.lean) | Labelled shape probabilities and both the point and tail probabilities of the mass outside the largest component. |
| Corollary 3 | [`conditionedOutside`](../lean/LateClique/OutsideConditional.lean) | Labelled shape given a regular finish and at least k vertices outside the largest component. |
| Lemma 4 | [`terminal`](../lean/LateClique/Run.lean) | The deterministic edge bound suffices to run the process to termination. |
| Lemma 5 | [`completion`](../lean/LateClique/Completion.lean) | A partial graph with large even deficit admits a regular completion. |
| Lemma 6 | [`reservation`](../lean/LateClique/Reservation.lean) | Probability of saturating an exterior set while leaving a fixed set untouched. |
| Corollary 7 | [`fixedFinish`](../lean/LateClique/Join.lean) | Lower bound for a prescribed regular subgraph and regular finish. |
| Proposition 8 | [`cliqueLower`](../lean/LateClique/Clique.lean) | Lower bound for a regular finish with a clique component. |
| Proposition 9 | [`logarithmicLower`](../lean/LateClique/Wormald.lean) | Joint and conditional lower bounds on the logarithmic scale. |
| Corollary 10 | [`wormald`](../lean/LateClique/Wormald.lean) | Divergence of the rescaled probability in Wormald's cubic conjecture. |
| Lemma 11 | [`exposureMean`](../lean/LateClique/Exposure.lean) | Expected Poisson mass for the stopped discrete exposure. |
| Lemma 12 | [`exposureTail`](../lean/LateClique/Exposure.lean) | Exponential lower deviation bound for the stopped mass. |
| Corollary 13 | [`rapidExposure`](../lean/LateClique/Track.lean) | Lower tail of the exposure at a fixed index. |
| Proposition 14 | [`clockLaw`](../lean/LateClique/ClockLaw.lean) | Joint concentration of exposure and the configuration of the active vertices. |
| Corollary 15 | [`finishLaw`](../lean/LateClique/ExactStage.lean) | A regular finish has probability tending to one for even total capacity. |
| Proposition 16 | [`cutBound`](../lean/LateClique/Isolation.lean) | A uniform bound for a prescribed cut with a small side. |
| Proposition 17 | [`macroscopic`](../lean/LateClique/Macro.lean) | Exponential exclusion of a cut with both sides of positive density. |
| Lemma 18 | [`tailProcess`](../lean/LateClique/Identification.lean) | Identification of the terminal recurrence with the success probability from a specified state. |
| Proposition 19 | [`tailLaw`](../lean/LateClique/TailLaw.lean) | Convergence, positivity and rational error bounds for the terminal recurrence. |
| Corollary 20 | [`cliqueLimit`](../lean/LateClique/TailLaw.lean) | Strict factorial lower bound for the limiting clique constant. |
| Proposition 21 | [`tailLower`](../lean/LateClique/Correction.lean) | A strict lower bound including the contribution from one internal transition. |
| Lemma 22 | [`smallProcess`](../lean/LateClique/SmallProcess.lean) | Exact product for a deficient clique and a regular exterior. |
| Corollary 23 | [`smallLimit`](../lean/LateClique/SmallLimit.lean) | Scaled limit of the deficient clique product. |
| Corollary 24 | [`smallLower`](../lean/LateClique/SmallLower.lean) | Lower bound for disconnection with a deficient clique. |

The auxiliary comparison statements `eligible`, `hazard`, `cutoff`, `lower`, `separation`, `generator`, `switchBound` and `tailLimit` are analytic estimates under their displayed hypotheses. The proof of the cubic conjecture uses the discrete graph argument in `wormald`. The proof of `disconnectionLaw` includes the exposure, cut, transfer and terminal estimates. Prior results on threshold behavior and cycle counts provide context in the article.

## Numerical scope

`tailLaw` and `tailLower` bound the limiting constants at every truncation index in their respective ranges. [Integer enclosures](../checks/bounds.py) apply these estimates using outward rounding, with exact fractions for the final upper and lower formulas. The decimal intervals and cubic graph classifications in the examples are outside the Lean proofs. [Finite tests](../checks/tail.py) compute the cubic separated-clique probability and its reservation lower bound by exact recursion.
