# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/CoarseCut/Challenge.lean) · [Solution](../lean/palomar/CoarseCut/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `CoarseCut`. The comparison namespace is `CoarseCutChallenge`. The integer expression `boundary` counts the external incidences of misplaced pure clusters after subtracting twice their induced edge count. The definition `pairGain` uses numbers of incident cut edges, and `cost` scales the annealing energy by five.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `pathVariance` | A two-point mixture gives the variance used for an insulated path. |
| Lemma 2 | `weightedBalance` | Quotient balance constrains the difference between pure error counts. |
| Lemma 3 | `incident` | The edge cover by incident sets and exceptions bounds total size. |
| Lemma 4 | `bounds` | The induced edge bounds imply complementary cost estimates. |
| Theorem 5 | `lower` | The complementary estimates and imbalance imply the lower bound. |
| Lemma 6 | `comb` | Substitution of the path construction gives the limiting ratio with finite correction. |
| Theorem 7 | `stable` | Near equality controls the size, side and composition of the misclassified clusters. |
| Lemma 8 | `meanRange` | The conditional mean expression lies between initial error and half order. |
| Lemma 9 | `adjust` | The final oriented distance is twice the number of unremoved errors on the larger side. |
| Lemma 10 | `leaves` | Edge and saturation bounds force many low-degree errors. |
| Lemma 11 | `growth` | Initial and final edge counts bound the number of additions. |
| Lemma 12 | `startPass` | The candidate counts persist through a prescribed prefix. |
| Lemma 13 | `improve` | An isolated error and a nonadjacent leaf give a gain of at least four. |
| Lemma 14 | `leafSwap` | Against nonadjacent individual maxima, a best swap realizes both maxima. |
| Lemma 15 | `cold` | The integer energy comparison gives the table of strictly improving moves. |

Theorems 5 and 7 take cost and imbalance inequalities as hypotheses. The graph estimates supplying these hypotheses, the normal limit, path and matching constructions, behavior of the algorithms and high-probability conclusions remain manuscript arguments. The low-temperature table compares individual moves.
