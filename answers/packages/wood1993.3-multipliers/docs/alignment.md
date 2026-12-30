# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/CutPrice/Challenge.lean) · [Solution](../lean/palomar/CutPrice/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `CutPrice` and the comparison namespace is `CutPriceChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `paths` | Pairwise disjoint arc sets, lower bounds on their least costs, a crossing witness and the budget give the rounded row with its side coefficient. |
| Proposition 2 | `uniform` | An upper bound for a common weight on every arc row. |
| Lemma 3 | `estimate` | Every tentative deletion gives an affine upper bound on the clipped score. |
| Lemma 4 | `affordable` | An affordable family has zero rounded value at every nonnegative multiplier. |
| Theorem 5 | `optimum` | At a sorted split, the next reciprocal maximizes the score and gives the exact count after rounding. |
| Proposition 6 | `valid` | A common lower bound rounds to a valid residual on every cut. |
| Theorem 7 | `bound` | The cut size and a guaranteed residual yield a lower bound valid for the whole unit interval. |
| Theorem 8 | `common` | The equalizing multiplier certifies a common lower bound. |
| Theorem 9 | `sharp` | The witness cuts impose a matching upper bound on every common score. |

The library uses natural costs and budgets, rational prices and the natural ceiling. In `paths`, the vertex indicator and arc variables are natural numbers, which includes the binary case. For a path from a source-side vertex to the sink, the first forward crossing supplies the hypothesis `cross`. The proof sums the charge covering the weight on each path. `Split` specifies the partition and the next cost, including ties. `Survives` tests every deletion within budget and `Certifies` tests the clipped score on a supplied finite family of cuts.

The manuscript supplies the graph interpretation of path and cut data, existence of a sorted split when costs exceed the budget in total, real-cost observations, the balanced flow formulation, the exact coefficient on a fixed support and the extremal network constructions realizing the witness hypotheses. Lean checks the arithmetic and finite family arguments under the displayed assumptions. The enumerations in the finite checks are illustrative.
