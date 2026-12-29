# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/BiasCut/Challenge.lean) · [Solution](../lean/palomar/BiasCut/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `BiasCut`. The comparison namespace is `BiasCutChallenge`. The relation `lexBest` minimizes integer cost with a natural priority in ties. The expression `score` subtracts the shared edge penalty from the sum of gains, `net` counts corrections minus errors per half and `energy` scales the quadratic objective by five.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `parity` | A positive sum without a profitable exchange must equal two with adjacent endpoints. |
| Lemma 2 | `preserve` | A maximum cost drop preserves a minimum and its priority. |
| Lemma 3 | `lowerMax` | Decreasing each maximizing gain makes the maxima compatible. |
| Lemma 4 | `combine` | Compatible bounds exclude a positive exchange. |
| Lemma 5 | `repack` | Reconnecting a pair of edges lowers any cut by at most two. |
| Lemma 6 | `sparseMargin` | Sparse edge and mark counts force an aggregate gain. |
| Lemma 7 | `bestPair` | A best pair attains each individual maximum to within two. |
| Lemma 8 | `barrier` | The quadratic mean profile separates the imbalance and overlap terms. |
| Lemma 9 | `scale` | The concentration exponent has a uniform lower bound in the time scale. |
| Lemma 10 | `margin` | A lower bound on surplus gives a gain drift inequality. |
| Lemma 11 | `dominate` | A competing false selection must have a large initial gain. |
| Theorem 12 | `surplus` | Supply, exception and competition bounds imply a strict surplus of true selections. |
| Lemma 13 | `amplify` | Combining the surpluses improves overlap. |
| Lemma 14 | `inward` | Positive cut gain and an inward move decrease energy. |
| Lemma 15 | `outward` | At balance any positive cut gain pays for the penalty. |
| Lemma 16 | `rebalance` | Severe imbalance forces a decrease on every inward move. |

Theorem 12 takes the competitor implication as a hypothesis. The graph switching, count comparison, entropy calculation, probability estimates, verification of the implication along a random pass and success statements are outside the formalization.
