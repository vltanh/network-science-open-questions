# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/FasterClock/Challenge.lean) · [Solution](../lean/palomar/FasterClock/Solution.lean) · [Dependencies](paper_routes.tsv)

The library namespace is `FasterClock`. Comparison targets use `FasterClockChallenge`. In `controlled`, $w$ is the base weight, $\ell$ lists spectral values, $c$ lists squared coefficients and $h,k$ are trajectories and their derivatives. The spectral control inequalities in (4) are hypotheses for all real times in Lean. The proof uses them on the residual interval. The finite semigroup application supplies them for all real times by spectral expansion. The compact maximum is expressed by existence of a time witnessing each coordinate bound.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `cauchy` | Weighted Cauchy–Schwarz inequality. |
| Lemma 2 | `centering` | Base variance controls the squared norm after weighted centering. |
| Lemma 3 | `scalarBudget` | Control at each time by an interval integral and a terminal cost. |
| Lemma 4 | `identity` | Integration of a spectral mode. |
| Lemma 5 | `decay` | Exponential decay of the integrated cost for offsets of at least one half. |
| Theorem 6 | `maximal` | Bound on the sum of terminal costs and integrals under the control inequalities. |
| Theorem 7 | `transfer` | Bound uniform over state-dependent choices of residual times. |
| Lemma 8 | `routing` | Aggregation of inequalities with bounded column loads. |
| Lemma 9 | `diagonal` | Comparison of heat sums from ordered eigenvalues in a common basis. |
| Lemma 10 | `power` | Bound for the logarithm divided by its argument. |
| Lemma 11 | `ratio` | Geometric decay from the majorant ratio identity. |
| Lemma 12 | `majorant` | Uniform bound on partial sums given the initial and tail estimates. |
| Theorem 13 | `tv` | Exponential estimate for all offsets given the squared bound for large offsets. |
| Lemma 14 | `lower` | Combination of the variance bounds for a separating event. |
| Theorem 15 | `fixedStart` | Combined estimate given spectral control, a residual-time bound and the trace majorant hypotheses. |

Lean checks the analytic inequalities and the combined finite statement. The identification of the graph generators, the stochastic time change, the spectral expansions producing (4), the moving particle inequality and its application to paths, the common basis and complete-graph multiplicities, the application of the majorant to these multiplicities, and the probabilistic sharpness examples are manuscript arguments. The graph statement (1) and the general Markov chain comparison (2) require those identifications.
