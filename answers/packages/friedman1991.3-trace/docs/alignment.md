# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/TraceSums/Challenge.lean) · [Solution](../lean/palomar/TraceSums/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/TraceSums/Defs.lean) give the survival recurrence and the scaled discrepancy of a polynomial array on integer squares.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `survivalMono` | Prove that survival probabilities are nonnegative and nonincreasing. |
| Theorem 2 | `loss` | Obtain a uniform geometric bound on survival when every state can reach a deficient row of a substochastic matrix. |
| Lemma 3 | `subdividing` | Charge the additional chain lengths at least twice when every edge is repeated. |
| Lemma 4 | `weightedCost` | Bound the product of walk growth and label costs. |
| Lemma 5 | `normalBound` | Prove absolute summability of the finite groups under a geometric majorant. |
| Lemma 6 | `squareTest` | Identify a polynomial converging to a constant along the integer squares. |
| Theorem 7 | `identify` | Recover a polynomial array from convergence of the scaled discrepancies at every order. |
| Corollary 8 | `normalize` | Give the values of the normalized array under those limits. |

Theorem 2 takes a finite transition matrix and the stated reachability assumption. Its application to oriented edges uses a counting argument on paper. Lemma 5 is a scalar summability statement applied to uniform bounds on the analytic functions. Theorem 7 and Corollary 8 take the discrepancy limits as explicit hypotheses. Their statements apply to arbitrary polynomial arrays satisfying those limits.

The manuscript establishes the ordered trajectory correspondence, analytic continuation and termwise pole extraction, component accounting, spectral comparison, Taylor estimates and discrepancy limits for the specific trace polynomials. The Lean statements do not construct the graph model or prove the limits for those polynomials.

The [exact checks](../checks/trace.py) compare reduced-word traces and unicyclic trajectories, test the component recurrences, and compute the limiting component contributions by truncated rational series.
