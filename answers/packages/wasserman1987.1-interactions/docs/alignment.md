# Interaction scores and partition rules

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/DyadScores/Challenge.lean) · [Solution](../lean/palomar/DyadScores/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The statement namespace is `DyadScoresChallenge` and the library namespace is `DyadScores`. Partitions are equivalence relations. The arguments of `residual` specify the order, scaled grand sum, incident row sums and raw entry. The ideal array is used only off the diagonal. In `decision` one can pad invalid witness indices with zero, and the error envelope is deterministic.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Theorem 1 | `feasible` | The equivalence closure is admissible exactly when any partition is. |
| Lemma 2 | `forced` | The closure consists precisely of pairs that must be together. |
| Theorem 3 | `split` | Two actors must be separate precisely when their components conflict. |
| Lemma 4 | `row` | The hollow centering formula gives zero row sums. |
| Lemma 5 | `leverage` | Diagonal coefficient of the residual operator on edges. |
| Theorem 6 | `scalar` | The two extreme scores separate exactly under a block-size inequality. |
| Lemma 7 | `tetrad` | Alternating sums of interactions preserve the raw contrast. |
| Lemma 8 | `classValue` | Three pair sums recover a class weight. |
| Lemma 9 | `perturb` | Four entry perturbations bound the error of an alternating contrast. |
| Lemma 10 | `roundUnique` | At most one integer lies strictly within a half unit. |
| Theorem 11 | `recovery` | Without singleton blocks a quarter-unit accuracy recovers the partition. |
| Lemma 12 | `halfExample` | A clique on half the actors gives a small residual. |
| Lemma 13 | `splitExample` | A balanced split with an outside pair gives a second extremal residual. |
| Lemma 14 | `offset` | Adding constants to either vector preserves the centered product. |
| Lemma 15 | `step` | A unit change of one coordinate changes the witness by at most two. |
| Lemma 16 | `signal` | First and second moments give the witness signal. |
| Theorem 17 | `floorBound` | The signal has a lower bound in terms of the smaller partner count. |
| Theorem 18 | `decision` | Uniform error prevents false separation and yields recovery with witnesses. |

The manuscript supplies the saturated likelihood interpretation, working variances, block-size extrema, classification of singleton ambiguities, passage to limiting sharpness and the stochastic application of McDiarmid's inequality. The comparator covers the listed statements. The random graph model, probability bound and programs are outside Lean.
