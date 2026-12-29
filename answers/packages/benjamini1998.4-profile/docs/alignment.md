# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Forecast/Challenge.lean) · [Solution](../lean/palomar/Forecast/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Forecast`. Nonnegative sequences start at index zero. The real $r$ is specified by positivity and $2r^2=1$. The function `envelope` is $Q$, expressed by its first-order recurrence with the base term. A finite interval sum `mass f m n` runs from $m$ up to but excluding $m+n$. The bounds for all finite intervals avoid an extended real sum in Lean.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `blockBound` | Discounted bound for the nonnegative second moment and increment recurrences. |
| Lemma 2 | `maxGap` | Lower bound on the difference of maxima for arbitrary real separation threshold. |
| Lemma 3 | `pairCost` | Probability weights on a finite set of real pairs, including zero weights. |
| Theorem 4 | `tailBound` | Interval bound from recurrences, potential endpoint bounds and one-step inequality. |
| Theorem 5 | `allocation` | Existence of a single nonnegative amplitude sequence meeting all the interval budgets. |
| Lemma 6 | `reverseBudget` | Necessity up to constants for the deterministic allocation. |
| Lemma 7 | `slopeControl` | Weighted Cauchy inequality and the Gaussian factor for a finite family. |

The weighted pairs in Lemma 3 need no independence hypothesis. The application takes the product of the upper law with itself. The proof in the manuscript uses stochastic domination to pass from the displayed finite sum to the next scale. Theorem 4 uses the resulting one-step inequality as a hypothesis. The slope inequality applies to the terms from windows contained in the future block.

The conditional laws and probabilistic reductions, the bound on tilted coins, passage to infinite tails, Gaussian integration and stationary realisation in the main result are outside the formal statements.
