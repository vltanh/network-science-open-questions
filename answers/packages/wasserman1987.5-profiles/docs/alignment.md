# Dyad likelihood comparisons in Lean

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/DyadProfile/Challenge.lean) · [Solution](../lean/palomar/DyadProfile/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace `DyadProfileChallenge` specifies the statements. `DyadProfile` contains their proofs. Law vectors and cell profiles are finite arrays. `gap` is the squared distance of square roots without a factor of one half. `kl` uses real logarithms with `log 0 = 0`, and `Covers` expresses the support requirement for a finite divergence. An uncovered positive observation excludes a model from a finite likelihood comparison. The product test works directly with probabilities including zero.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `divergence` | Divergence bounds squared root distance for covered laws. |
| Theorem 2 | `pooling` | The weighted loss splits at the fitted mean of each color. |
| Theorem 3 | `optimal` | The pooled likelihood has a quantitative gap from competitors. |
| Lemma 4 | `triangle` | An intermediate vector bounds the distance between two laws. |
| Lemma 5 | `separated` | Fitted rows that agree outside an actor pair incur a separation cost. |
| Theorem 6 | `minority` | The class loss grows with the number of minority actors. |
| Theorem 7 | `collision` | Forcing different true cells into one group requires fit loss or sampling error. |
| Lemma 8 | `affinity` | The probability affinity gives the squared root distance. |
| Theorem 9 | `competition` | An independent product law satisfies a likelihood-ratio tail bound. |
| Theorem 10 | `family` | The comparison holds over a finite family of candidate tables. |

`row` includes the dummy diagonal. `spread` excludes both actors. In `minority` the true labels have an arbitrary type. The parameter `e` can be any lower bound on the number of actors outside a single true label in that candidate block. The independent product in `competition` and `family` is indexed by unordered dyads in one fixed orientation. The likelihood-ratio bound in the paper uses the same event at common zeros.

The manuscript supplies the reversal and counting arguments, the enumeration of fitted tables and majority assignments, the binomial concentration step, the assembly of the joint recovery bound, identifiability and the lower examples. These steps lie outside the comparator. The finite calculation is a separate exact check of the scoring rule.
