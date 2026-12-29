# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/PortParity/Challenge.lean) · [Solution](../lean/palomar/PortParity/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespaces are `PortParity` for the library and `PortParityChallenge` for comparison. The local type `Bit` is $\mathbb F_2$. The function `atHit` gives the pre-hit bit $s+A_i(x)+\Delta_i$ and `evades` asks for an assignment of the free bits and initial sheet with this value one at all hits through index $t$. The Lean names `δ` and `b` in these equations denote $\Delta$ and $b'$ respectively. The proof takes the difference equations as hypotheses. The character `char` and the bounds on geometric weights take rational values.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `portPair` | Complementary slots give distinct sheet bits. |
| Lemma 2 | `consecutive` | Evasion is equivalent to solving the system of consecutive differences. |
| Theorem 3 | `witness` | A separating functional certifies failure of evasion in both directions. |
| Lemma 4 | `xor` | The binary character converts addition to multiplication. |
| Lemma 5 | `orthogonal` | The average over the dual detects zero. |
| Lemma 6 | `signProduct` | Row addition corresponds to multiplying characters. |
| Theorem 7 | `transform` | The character sum detects a zero sum of selected rows. |
| Lemma 8 | `subsetSum` | Binomial expansion for nonempty subsets. |
| Lemma 9 | `smallMoment` | Linear upper bound in the small moment range. |
| Lemma 10 | `momentBound` | Total weight of nonempty subsets in that range. |
| Lemma 11 | `quadratic` | Quadratic remainder after subtracting singleton contributions. |

For Theorem 3 the formal proof uses a dual functional on the quotient by the image. The construction of port tables and their graph interpretation, the distribution of the random walk, signed excursion estimates, norm concentration, finite horizon argument, complexity and asymptotic bounds are outside the Lean claims.
