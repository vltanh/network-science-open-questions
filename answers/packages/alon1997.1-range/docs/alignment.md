# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ColorForest/Challenge.lean) · [Solution](../lean/palomar/ColorForest/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `ColorForest`. The comparison namespace is `ColorForestChallenge`. The shared definitions `wrong` and `joined` give the error weight and the coloring obtained by combining child assignments.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `thin` | Successive independent retention probabilities multiply to the target. |
| Lemma 2 | `sumNorm` | Entry and mass bounds control a squared norm. |
| Lemma 3 | `clipLoss` | Radial clipping loses at most a quadratic bound. |
| Lemma 4 | `calibrate` | The scalar calibration parameter lies in the grid interval. |
| Lemma 5 | `rates` | The label intensities sum to the total. |
| Lemma 6 | `gapMass` | The order statistic probability has a positive expansion. |
| Lemma 7 | `warning` | The numerical error majorant contracts. |
| Theorem 8 | `support` | Erroneous output weight is bounded by input charges under the gate hypothesis. |
| Lemma 9 | `pairs` | A product sum is bounded by a squared mass bound. |
| Lemma 10 | `block` | The output inequalities preserve signal and square the rescaled error bound. |
| Lemma 11 | `tailStep` | The rational inequality controls the logarithmic derivative. |
| Lemma 12 | `pathProduct` | The initial path factor is strictly below one given a signal bound. |
| Lemma 13 | `charge` | A product bound yields exponential decay. |
| Lemma 14 | `residual` | Each marked path intersects the anchor set. |
| Theorem 15 | `combine` | Colorings agreeing on a fixed boundary combine across separated child regions. |

Theorem 8 assumes a local support inequality and the actual child colors differ from the parent color. Theorem 15 assumes separation of child regions and proper assignments on their unions with the boundary. Its assignments are functions on the ambient vertex type restricted by hypotheses to these sets. The manuscript supplies the applications. Spectral approximation, the tree law, numerical enclosures, probability transfer, algorithmic implementation and the high-probability guarantee are outside the formalization.
