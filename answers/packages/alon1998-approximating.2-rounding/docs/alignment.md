# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ThetaRatio/Challenge.lean) · [Solution](../lean/palomar/ThetaRatio/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `ThetaRatio`. The comparison namespace is `ThetaRatioChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `gaussianBarrier` | The numerator of the bivariate quadratic penalty above the threshold has the required lower bound. |
| Lemma 2 | `densityTest` | The numerical density threshold contradicts the sparse Ramsey bound for the indicated logarithm. |
| Lemma 3 | `edgeMass` | For a finite probability law the conditional density bound gives the unconditional lower bound on ordered edge mass. |
| Lemma 4 | `penaltyBound` | The logarithmic errors in the lower bound for the Gaussian tail fit the stated penalty estimate. |
| Lemma 5 | `roundStep` | A finite admissible rounding law forces the order recurrence. |
| Theorem 6 | `orderBound` | The recurrence hypotheses through the terminal integral coloring parameter imply the order bound. |
| Lemma 7 | `highScores` | The number above a threshold bounds the sum of real scores bounded by one. |
| Theorem 8 | `handleBound` | A rounding profile and the high-score cardinality bound imply the finite handle inequality with the integer threshold. |

`RoundLaw` records a finite probability vector, sizes normalized by the cutoff, ordered edge counts divided by its square and the hypotheses in (4). The predicate `profile` includes the initial condition and (5). Theorem 8 takes the numerical bounds on the threshold and its level set as hypotheses.

The unnumbered main theorem applies the numbered estimates. The Gaussian sampling law and tail integration, sparse Ramsey input, graph reductions by projection, verification of the recurrence hypotheses, choice of threshold and asymptotic consequences are manuscript arguments.
