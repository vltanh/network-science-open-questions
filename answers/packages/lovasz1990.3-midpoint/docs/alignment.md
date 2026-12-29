# Reading the formal statements

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Midpoint/Challenge.lean) · [Solution](../lean/palomar/Midpoint/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The declarations below have namespace `MidpointChallenge` in the statement file and `Midpoint` in the library. The source rule `Rule` uses an injective lattice labelling of a finite set, a feasible midpoint update, a feasible doubled displacement and maximality over nonnegative lengths. Convexity guarantees feasibility of the midpoint when the doubled displacement belongs to the body. The proof only needs the rule on the finite state space.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `exposed` | A moving point receives no arrivals from distinct states. |
| Theorem 2 | `attrition` | At this point the integer mass after any number of iterations equals the initial mass times a power of the diagonal count. |
| Theorem 3 | `stationary` | The constant mass has balanced columns exactly for the identity walk. |
| Lemma 4 | `apex` | A midpoint in the truncated cone is zero exactly when its source is zero. |
| Lemma 5 | `joins` | Unit coordinate decreases connect each lattice point in the cone to the origin. |
| Lemma 6 | `sandwich` | The central lattice box belongs to the cone. |
| Lemma 7 | `trap` | The central point mass on the short interval is fixed under the printed update with optional holding. |
| Theorem 8 | `reference` | Explicit modes give the full trajectory for the lazy adjacent update. |
| Lemma 9 | `rounding` | On the interior and on the full interval with upward rounding the update reduces to the same maps on labels. |
| Theorem 10 | `coding` | Binary sign codes give a single integer quotient after iteration. |
| Lemma 11 | `fibres` | Each output label has one input pair of each parity. |
| Lemma 12 | `tally` | Consecutive cuts differ by the label count, equal to the lower quotient or its successor. |
| Theorem 13 | `profile` | The total absolute discrepancy of the label counts has a closed form. |
| Lemma 14 | `lastBin` | For the final starting label the last count is the upper quotient. |
| Lemma 15 | `endpointChange` | Moving a single code from the last bin to an endpoint gives the specified discrepancy correction. |

For Theorems 2 and 3, divide `traffic` by the number of signed directions plus the extra holding choices to obtain the probability update. The strict diagonal deficit is independent of this denominator. For Theorem 13 divide the discrepancy by $2qN$ with $N=2^t$ to obtain total variation on the labels.

The manuscript supplies the probabilistic interpretations, real ball inclusions, convergence arguments, extension of the sign code to the negative endpoint label, chord averaging and warm start examples. The formal proofs establish the discrete obstruction and algebraic identities above. The rounding variant is a separate walk. The negative comparison concerns mixing to full uniform for the printed rule on a fixed body.
