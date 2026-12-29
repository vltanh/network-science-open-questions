# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/MarkedLaw/Challenge.lean) · [Solution](../lean/palomar/MarkedLaw/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `MarkedLaw` and the comparison namespace is `MarkedLawChallenge`. The log likelihood is `logWeight`, the recurrence for $e_r$ defines `coefficient`, and `target` is the right side of Aldous's equation (80).

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `shift` | Composition of the cubic penalty. |
| Lemma 2 | `insertion` | Scalar likelihood identity for one insertion. |
| Theorem 3 | `many` | Product factorization for a finite tuple of inserted excursions. |
| Lemma 4 | `cancel` | Cancellation of the Poisson exponential with the tilt. |
| Lemma 5 | `riccati` | Algebraic substitution in the differential equation. |
| Lemma 6 | `step` | Coefficient recurrence in linear form. |
| Lemma 7 | `damping` | Cubic bound uniform on a left half-line. |
| Lemma 8 | `kernel` | Ratio estimate for weighted kernel masses. |
| Lemma 9 | `contraction` | Uniqueness under uniform contraction on a half-line. |
| Lemma 10 | `contour` | Elimination using the index recurrence. |
| Lemma 11 | `balance` | Adjacent flux identity under the recurrence. |
| Theorem 12 | `telescope` | Finite normalization sum under the recurrence. |
| Lemma 13 | `half` | Product over half integers. |
| Theorem 14 | `bicyclic` | Reduction of the single-profile coefficient to Aldous's expression. |

The stochastic calculus, conditional distributions, fractional integration, formal power series and contour estimates remain manuscript arguments. The comparison does not formalize the probability space or the distributional claims.
