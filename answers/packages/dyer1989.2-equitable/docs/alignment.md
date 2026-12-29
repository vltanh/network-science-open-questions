# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Equitable/Challenge.lean) · [Solution](../lean/palomar/Equitable/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Equitable`. Row inner products use `dotRow`, column sums over a selected set use `col` and the sum on a rectangle of a centered matrix uses `excess`. In `margin` and `switched` `p` and `q` are the minimum and maximum normalized cross degree.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `tiltedCounts` | The density identity at zero mean. |
| Lemma 2 | `transfer` | Transfer of a nonnegative weighted mean by a count bound. |
| Lemma 3 | `centerBound` | Centering under a lower degree bound. |
| Lemma 4 | `energy` | Squared column sums from the row products. |
| Theorem 5 | `rectangle` | Rectangle estimate by Cauchy. |
| Lemma 6 | `scale` | Discrepancy linear in a side bound. |
| Lemma 7 | `localGap` | Strict width gap for small exchanges. |
| Lemma 8 | `largeGap` | Sufficient large-exchange inequality. |
| Lemma 9 | `margin` | Strict gap under the single margin. |
| Theorem 10 | `switched` | The degree and rectangle inequalities imply a positive width difference. |
| Lemma 11 | `sampleErrors` | Errors after ranking bounded by the tail on one side. |
| Lemma 12 | `blockTest` | Comparison of total crossings from block bounds. |
| Lemma 13 | `contaminated` | Positions touched by displaced vertices. |
| Lemma 14 | `pivot` | Inversion from an imposed common-neighbour shift. |
| Lemma 15 | `obstruction` | Limit on overlap at a given signal strength. |

The proof of the main result uses these statements in a graph and probability argument. Interpretation of the degree data, concentration, reweighting the graph law, correctness of the search, running times and asymptotic thresholds are outside the formal scope. The [diagnostics](../checks/equitable.py) test the finite calculations independently.
