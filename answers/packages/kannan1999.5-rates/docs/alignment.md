# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Reversal/Challenge.lean) · [Solution](../lean/palomar/Reversal/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `Reversal` and the comparison namespace is `ReversalChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `diagonal` | The local square has boundary energy equal to the diagonal energy plus the squared alternating contrast. |
| Theorem 2 | `compareRates` | Given the form bounds, parity witness and attained minima, the normalized comparison and strict improvement test hold. |
| Lemma 3 | `tangent` | Each positive pair defines a linear lower support of the directed logarithmic term. |
| Lemma 4 | `localStep` | A half-lazy step bounds the directed term by the sum over the coupled edges with the coincident cases removed. |
| Theorem 5 | `decay` | The permutation identities imply contraction of the sum over directed edges. |
| Lemma 6 | `dissipation` | The directed sum bounds a single step of entropy dissipation. |
| Theorem 7 | `budget` | The finite entropy drop is bounded by half the decrease of the directed sum over any number of steps. |
| Lemma 8 | `moments` | Starting from positive signs, the transition rule gives a probability law with the stated mean and variance bound. |
| Theorem 9 | `obstruction` | The sign sum gives the stated lower bound on total variation against any law with the second moment bound. |

In `compareRates` the parameters `A` and `B` denote the manuscript's forms $A$ and $F$. The normalizing constant is the expression `C+r*D`. The index type `X` may be infinite. For the spectral application it is the mean-zero unit sphere. The hypotheses `base` and `mixed` express both attainment and the lower bound everywhere. The hypothesis `parity` supplies a vector with the required form values.

`Frame` records the neighbor map, the permutation between edge labels at its endpoints, the reverse-edge identities and the opposite-corner equality. It does not assume a regular group action. The manuscript constructs these permutations on tournaments by the common-arc and disjoint-arc cases. With $C$ labels, `walk` is the half-lazy triangle transition. `edge` is directed, and the sum `cost` includes both edge directions without averaging. `raw` is the unnormalized entropy sum. `budget` applies to positive functions and finite iteration.

`Flips` assumes a transition matrix with probability rows, signs of square one, $B\ge2$ and the displayed rule for every function of the sign sum. `row` computes the law from a point mass. The comparison law in `obstruction` only needs the specified second moment and unit mass with nonnegative entries. Independence in the block application is a property of the uniform target.

The manuscript supplies the tournament constructions and form bounds, finite spectral interpretation, all-times distance procedure, entropy limit and continuous time refinement, conversion to discrete time, product spectra, asymptotic mixing orders and the spatial localization argument. These parts and the executable checks are outside the Lean claims.
