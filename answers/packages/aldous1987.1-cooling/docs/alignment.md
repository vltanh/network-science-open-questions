# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Cooling/Challenge.lean) · [Solution](../lean/palomar/Cooling/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `Cooling` and the comparison namespace is `CoolingChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `metropolis` | Shifted Gibbs masses grow on the band and balance accepted proposals. |
| Lemma 2 | `layers` | The cut inequality extends from indicators to minima of nonnegative function values. |
| Lemma 3 | `rayleigh` | The absolute quadratic form of the killed kernel is bounded for signed functions. |
| Theorem 4 | `contraction` | The squared weighted norm contracts without any additional holding probability. |
| Theorem 5 | `survival` | A backward product with increasing weights bounds the squared survival norm. |
| Theorem 6 | `obstruction` | The initial weighted exit probability is at most the sum of outgoing weights. |
| Lemma 7 | `leakage` | A terminal function bounded above on the inner set has a stage bound on the outer set. |
| Theorem 8 | `cooling` | The terminal failure payoff for a nested schedule is bounded by the sum of survival radii and leakage budgets. |

The finite proofs use matrix products. In `Expands`, the cut inequality is (5). A `Step` holds the stochastic transition, the weight of the killed kernel, a cut bound and a leakage budget. `Growing` requires pointwise ordering and the expansion hypotheses on each restriction. Stochasticity and the bounds (2) and (3) belong to `Control`. The radius inequality is `Phase.scale`, and `Schedule` concatenates stages with their error bounds. The library accepts zero weights and products of length zero. For the graph application the stages have positive length and the weights are positive throughout the band.

The manuscript supplies the graph substitution from Lemma 1 to (5), the probability interpretation, absorption at first hit, the logarithmic simplification (4), the polynomial step conclusion, the cube comparison with fixed temperatures and the calculation concerning the printed spanning tree threshold. The finite checks are illustrative.
