# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/LateClique/Challenge.lean) · [Solution](../lean/palomar/LateClique/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/LateClique/Defs.lean) fix the Poisson tail, the clock cutoff and the reservation bound. The latter is a function of the complementary order and an upper bound on elapsed time.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `eligible` | Bound the reciprocal of the eligible count by the inverse square of the remaining step count. |
| Lemma 2 | `hazard` | Solve the differential inequalities for the killed degree distribution by integrating factors. |
| Lemma 3 | `cutoff` | Bound the union estimate at the specified logarithmic cutoff. |
| Lemma 4 | `lower` | Bound the reservation expression from below on the logarithmic scale. |
| Theorem 5 | `separation` | Prove divergence on the inverse-square scale for any sequence satisfying the eventual reservation lower bound. |
| Lemma 6 | `generator` | Sum the product jump inequalities over a weighted incidence system. |
| Lemma 7 | `switchBound` | Deduce growth of the layer weights from the forward and reverse bounds. |
| Lemma 8 | `tailLimit` | Telescope the recurrence and deduce the limit under the stated convergence assumptions. |

Lemma 2 takes ordinary derivatives on the nonnegative half line, including at zero via the matrix exponential extension. Lemma 6 uses a sum identity for the incident rates. In Lemma 8, Lean indexes the coefficients for the transition to step $j+1$ by $j$.

The formal results are analytic or algebraic implications. In particular Theorem 5 assumes the numerical lower bound. The manuscript proves that the conditional probability satisfies it, using the exponential-clock representation, saturation theorem, forward equations and disjoint reservation events. The product expectation estimate, moment bounds, matching switch construction, degree process inputs, verification of the recurrence hypotheses and derivation of the main asymptotic are manuscript proofs. No Lean statement expresses the distribution of the full random graph.

The [exact checks](../checks/tail.py) use rational arithmetic to compare the recurrence with direct choices of eligible pairs, to test the integrating factor and to compare reservation with total joint disconnection at order eight.
