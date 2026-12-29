# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/TreeContour/Challenge.lean) · [Solution](../lean/palomar/TreeContour/Solution.lean) · [Dependencies](paper_routes.tsv)

The library namespace is `TreeContour` and the comparison namespace is `TreeContourChallenge`. In the lift, `pairs` gives $D_m$, `weight` gives $B_k$ and `dilate` gives $b_k$. The real parameter $d$ of `weight` represents $d(j,l)$ and the argument $l$ represents $m-k$. Lean interprets $0^0=1$, so the defining power in `dilate` has the required value at zero remaining edges.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `scale` | Equality of the scaled powers for all residual budgets. |
| Lemma 2 | `coefficient` | Exact graph coefficient after dilation and factorial normalization. |
| Lemma 3 | `height_pos` | Positivity of the angular normalizer. |
| Lemma 4 | `decrease` | Strict decrease of the normalizer. |
| Lemma 5 | `peak` | Comparison of peak ratios. |
| Lemma 6 | `slope` | Derivative of the rate function. |
| Lemma 7 | `decay` | Weak and strict slope inequalities. |
| Lemma 8 | `linearTerm` | Multigraph coefficient of the first correction. |
| Lemma 9 | `simplicity` | Simple graph shift in the linear coefficient. |
| Lemma 10 | `nonzero` | Nonvanishing of the coefficient pair. |
| Lemma 11 | `support` | Nonvanishing argument for the signed correction. |
| Lemma 12 | `phaseSlope` | Derivative of the real phase of (10.11). |
| Lemma 13 | `wrongSign` | Real slope signs on either side of the outer saddle. |

Lean covers the scalar lemmas. Coefficient extraction, complex integration, uniform error estimates, the threshold criterion, the probability law and its total variation expansion are manuscript arguments.
