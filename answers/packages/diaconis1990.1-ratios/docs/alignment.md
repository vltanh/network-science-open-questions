# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/RatioOrbit/Challenge.lean) · [Solution](../lean/palomar/RatioOrbit/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `RatioOrbit`. Comparison targets are in `RatioOrbitChallenge`. The formal statements use probability columns for the symmetric kernels. Their uniform stationary law multiplies every gap by the same positive factor in passing from probabilities to likelihood ratios. In the abstract classification `orbit` acts on pairs of gaps starting at $(1,0)$, which is the bottom density's gap vector up to a positive factor. Strict order refers to positive times.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `scalar` | Nonnegative action from one positive test. |
| Lemma 2 | `recurrence` | Second order recurrence for the first column of powers. |
| Lemma 3 | `escape` | Escape from the quadrant under the stated sign conditions. |
| Theorem 4 | `weakTest` | Exact criterion for a nonnegative orbit. |
| Theorem 5 | `strictTest` | Exact criterion for a strictly positive orbit after time zero. |
| Lemma 6 | `difference` | Action of a matrix with unit row sums on adjacent gaps. |
| Lemma 7 | `reversibleOrder` | Detailed balance implies the needed comparison of diagonal entries of the gap matrix. |
| Theorem 8 | `lazy` | Strict orbit implies preservation for a nonnegative lower diagonal entry under the sign condition. |
| Lemma 9 | `threeChain` | Positivity, symmetry and row sums of K. |
| Theorem 10 | `threeEndpoint` | Bottom law and strict order at every positive time under K. |
| Lemma 11 | `threeFailure` | Ordered law with negative final gap after a step of K. |
| Lemma 12 | `fourChain` | Positivity, symmetry, row sums and diagonal bound for the stated parameter interval. |
| Lemma 13 | `moments` | Scaling of the contrasts. |
| Lemma 14 | `coneStep` | One step gives strict order and preserves the contrast inequality. |
| Theorem 15 | `coneOrbit` | Strict order under iteration from the specified cone. |
| Theorem 16 | `fourEndpoint` | Bottom law and strict order at every positive time in the family. |
| Lemma 17 | `fourFailure` | Ordered law with explicit last gap after a step in the family. |
| Lemma 18 | `delayChain` | Positivity, symmetry, row sums and diagonal bound of Q. |
| Lemma 19 | `ratioGrowth` | Strict increase of the quotient of power differences. |
| Lemma 20 | `gapFormula` | Adjacent gaps for the given family of initial vectors under Q. |
| Theorem 21 | `delay` | Arbitrary positive delay before reversal from a decreasing law. |

The deduction from Fill and Kahn, the general relation between densities and reversal, the interpretation of the algebraic criteria as minimal state sizes, the weak tie example and the perturbations to positive strictly decreasing laws are manuscript arguments. The delay theorem uses a starting law allowed to have zero coordinates. The horizon can depend on the kernel but must work uniformly over the starting laws for the impossibility result to apply.
