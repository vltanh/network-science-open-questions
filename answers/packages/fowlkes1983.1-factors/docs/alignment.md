# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/CutFactors/Challenge.lean) · [Solution](../lean/palomar/CutFactors/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace `CutFactors` uses a function on finite row and column types with natural values. `row` and `col` take its margins. Zero sizes are allowed. This includes residual tables of partial assignments. The identity $x^2=x(x-1)+x$ identifies the ordered pair convention with [Fowlkes and Mallows, §2](https://doi.org/10.1080/01621459.1983.10478008) on summing over entries of total mass $n$. The table realization by leaf assignments appears on the opening page of the paper.

Indices start at zero in `layer` and `weight`, so threshold $t$ appears at $t-2$. The cap $N$ includes all relevant thresholds whenever it bounds the row sizes. Even if a column is larger, omitted terms have zero common mass. In `factors` the divisions and square root use real arithmetic. The profile $U$ is a natural number. The corrected `envelope` is the integer $3W$. The production rule `Greedy` permits either choice among equal largest sizes and requires a strictly positive step until the margins vanish.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `profile_bound` | Bounds the ordered pair score by the ordinary profile and that profile by both pair totals. |
| Theorem 2 | `split_score` | Positive pair totals give the exact product with both factors in the unit interval for the ordinary profile. |
| Lemma 3 | `profile_step` | The profile drops by at most three halves of the score contributed by the chosen cell. |
| Lemma 4 | `greedy_exists` | Every instance with equal totals admits a finite greedy run. |
| Theorem 5 | `greedy_bound` | Every run has the prescribed margins and achieves at least two thirds of the profile. |
| Theorem 6 | `sharp` | For (2,2) against (3,1), a greedy table attains the maximum two and the profile is three. |
| Lemma 7 | `weight_add` | Each corrected weight is nonnegative and superadditive. |
| Lemma 8 | `weight_total` | The corrected weights sum to three times the ordered pair count. |
| Theorem 9 | `envelope_bound` | Three times every table score is at most the scaled envelope. |
| Lemma 10 | `height_loss` | Partial sums of weights control the loss for arbitrary matched size and remainder. |
| Theorem 11 | `greedy_envelope` | The scaled envelope is at most four times the greedy score for every run. |
| Theorem 12 | `envelope_sharp` | The scaled envelope can be eight when the optimal score is two. |

The choice $Z=\min(U,W)$ and its product formula follow by taking the minimum and canceling a positive factor in the manuscript. The interpretations of the two cut shapes, the characterization of equality, the algorithms and their complexity, and the deduction conditional on [Wang, Theorem 1.1](https://arxiv.org/abs/2612.12535v1) are outside the Lean statements. The independent executable checks concern finite instances.
