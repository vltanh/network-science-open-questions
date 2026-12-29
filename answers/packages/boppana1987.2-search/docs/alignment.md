# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/CutSearch/Challenge.lean) · [Solution](../lean/palomar/CutSearch/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `CutSearch`. The comparison namespace is `CutSearchChallenge`. The definitions `estimate`, `nearSet`, `farther` and `signal` give the node bound, its witness set, the endpoint selection and the separation parameter.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `sandwich` | A residual bound gives both inequalities for the estimate. |
| Lemma 2 | `nodeWitness` | A competitive upper bound forces a small gap at the farther endpoint. |
| Theorem 3 | `width` | The prefix values inject into the near set. |
| Lemma 4 | `weighted` | A weighted count is bounded by a sum over individual witnesses. |
| Lemma 5 | `discrepancy` | The within and across probability difference factors. |
| Lemma 6 | `variances` | An intermediate probability has bounded variance. |
| Lemma 7 | `score` | The signal controls the separation and its variance normalization. |
| Lemma 8 | `cutPairs` | The mismatch count gives the number of affected pairs in each direction. |
| Lemma 9 | `factor` | The tilted product has a squared remainder. |
| Lemma 10 | `clipped` | Truncation of the tilt bounds the remainder. |
| Lemma 11 | `densityBound` | The signal bounds a squared density difference. |
| Lemma 12 | `contract` | The comparison of error counts implies contraction. |
| Theorem 13 | `certificate` | Diagonal margins and a restricted quadratic bound imply a strict score comparison. |

Theorem 3 assumes that endpoints have the prescribed prefixes, estimates and triangle bounds. Theorem 13 assumes the coordinate relations, symmetry and restricted quadratic bound. The manuscript supplies their applications to the algorithm. The spectral decomposition, norm and probability estimates, search implementation, expected work and the Dyer–Frieze corollary are outside the formalization.
