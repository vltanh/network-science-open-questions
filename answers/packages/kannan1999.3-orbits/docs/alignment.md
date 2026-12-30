# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ScoreOrbits/Challenge.lean) · [Solution](../lean/palomar/ScoreOrbits/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `ScoreOrbits`. The comparison namespace is `ScoreOrbitsChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `differences` | Second and fourth difference sums in a centered vector reduce to power sums. |
| Lemma 2 | `jumps` | Weighted first and second jump sums for the balanced array are explicit. |
| Lemma 3 | `regression` | A symmetric array with linear regression gives the exchange identity for every real test. |
| Lemma 4 | `excess` | Normalized weights and a density bound give a total variation upper bound. |
| Lemma 5 | `flipPair` | The actual forward triangle reversal preserves scores, increments both disagreements and admits the reverse update. |
| Lemma 6 | `outSteps` | The score and cardinality conditions give the forward pair count. |
| Lemma 7 | `backSteps` | The reverse candidate count is the squared disagreement level. |
| Theorem 8 | `rare` | Double counting reversible pairs gives exponential growth of layer sizes. |
| Theorem 9 | `lower` | A rare event in each fibre bounds the effect of arbitrary reweighting by a score statistic. |
| Lemma 10 | `budget` | The pair orbit inequality controls the integer proposal budget. |
| Lemma 11 | `cancel` | Acceptance and orbit bit factors yield constant marked mass. |
| Theorem 12 | `uniform` | For a finite group action, the marked probability sum is independent of the target orbit under the ticket bounds. |

The binary exterior representation `Board` uses real entries. The predicate `layer` enforces zero or one, complementary entries off the diagonal, no loops, the exterior row sums and the disagreement counts. The inequality hypotheses in `room` are the displayed bounds on the scores and the exterior set sizes. The layer comparison assumes finite sets specified exactly by the predicate. The class-law argument uses `distance`, the sum of positive differences, equal to total variation on probability vectors. The sampling result uses `ticket`, the probability of a single success with its output and mark.

The paper supplies the projection from labelled score laws, the conditional binomial model, the orientation likelihood estimate, characteristic function limit, permutation support and orbit size estimates, the specializations to tournaments and the time and bit bounds. These arguments and the Python implementation have no Lean verification.
