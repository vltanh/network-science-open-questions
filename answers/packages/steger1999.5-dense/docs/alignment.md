# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/EdgeOrders/Challenge.lean) · [Solution](../lean/palomar/EdgeOrders/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/EdgeOrders/Defs.lean) give event masses and the mixed difference under two permutations.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `tangent` | Bound the negative logarithm of the admissible pair fraction by its tangent. |
| Lemma 2 | `logAverage` | Compare the logarithm of a finite weighted average with the mean logarithm. |
| Lemma 3 | `expansion` | Expand a forbidden pair indicator about the sampling fraction. |
| Lemma 4 | `absorption` | Absorb the quadratic interaction in the local second moment estimate. |
| Lemma 5 | `difference` | Average a sign-changing test against a mixed difference of weights. |
| Lemma 6 | `cross` | Cancel terms involving at most one of the swapped pairs. |
| Lemma 7 | `constantMatch` | Evaluate the remaining difference between the leading normalization and tilt constants. |
| Lemma 8 | `success` | Bound the success probability from below by summing a pointwise lower bound. |
| Theorem 9 | `restart` | Deduce an eventwise total variation bound after conditioning on success. |

The finite logarithm and swap statements are applied to the mark cube by integration in the paper. Theorem 9 applies to abstract point masses. Its lower-bound hypothesis is proved for the one-run graph law in the manuscript. The path counting, asymptotic enumeration estimate, conditional moment and rank arguments, entropy calculation and error summation are manuscript proofs. Lean does not assert the asymptotic result for the graph algorithm.

The [exact checks](../checks/orders.py) test direct transition probabilities, bad-pair means, the centred expansion, rank swaps and the interaction integrals.
