# Formal scope

The [manuscript](paper.pdf) states the random cover result. The [Challenge](../lean/palomar/HashimotoEdge/Challenge.lean) specifies the formal claims, and the [proof routes](paper_routes.tsv) identify dependencies between numbered results.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `strong` | Test strict edge inequalities on reciprocal pairs. |
| Lemma 2 | `positions` | Bound the numbers of branch vertices and compressed edges. |
| Lemma 3 | `residual` | Bound a sum with minimum traversal multiplicity under lengthening. |
| Lemma 4 | `parity` | Extract the two parity polynomials from opposite bases. |
| Lemma 5 | `pairedSeries` | Sum the parity series in the paired variable. |
| Lemma 6 | `budget` | Bound pole orders and characterize extremal parameters. |
| Lemma 7 | `portPairs` | Solve the port balance equations at a cubic vertex. |
| Lemma 8 | `factors` | Simplify the products of image choices and transfer residues. |
| Lemma 9 | `marked` | Evaluate the marked loop and tail factors. |
| Lemma 10 | `cancellation` | Cancel a reciprocal pair in the odd trace. |
| Lemma 11 | `firstLap` | Sum the first-lap terms in the determinant factorization. |
| Lemma 12 | `oddSum` | Bound the tail of the odd trace series. |
| Lemma 13 | `boundary` | Combine the marked loop and fixed tail contributions. |
| Lemma 14 | `reality` | Test a nonreal root of a real quadratic. |
| Lemma 15 | `compactification` | Delete growing lengths at a determinant zero in the limit. |
| Lemma 16 | `geometricTail` | Sum a polynomial times the geometric length bound. |
| Lemma 17 | `errorSeries` | Continue the error series in its open disk. |
| Lemma 18 | `termSeries` | Sum one binomial progression. |
| Lemma 19 | `clearing` | Clear the proposed finite denominators on a connected set. |
| Theorem 20 | `finitePoles` | Exclude infinitely many pole limits for a finite expansion. |
| Lemma 21 | `exclude` | Remove a set with a right gap from an approaching family. |
| Lemma 22 | `cascade` | Propagate fresh values to all higher orders. |
| Theorem 23 | `obstruction` | Exclude a finite expansion given the gaps, approach and pole limits. |

## Interpretation

The parity lemmas extract opposite real bases in a binomial polynomial basis. The budget uses the minimum degree inequality on a compressed type and assumes the pole order bound in terms of the number of exceptional chains. The cubic factors take the port equations, multiplicities and transformations of marked tours as inputs. The odd series assumes a bound by a fixed multiple of the forward degree to the length.

The compactification lemma concerns a converging sequence of determinant zeros with each length fixed or diverging. The analytic obstruction assumes a generating function on a common connected set containing zero with nonzero scaled limits at reciprocal real bases. It also requires the initial nonempty family, approach from above at successive orders, and right gaps in the excluded sets. The identity theorem and finite denominator argument then preclude any finite expansion at the stated error scale.

The graph enumeration, transfer bounds, construction of the continuation, identification and propagation of actual graph poles, effective extraction, correspondence with rooted maps, leading coefficient formulas and low-degree cases are manuscript arguments. The graph result has no end-to-end formal proof.

## Checks and attribution

The [trajectory checks](../checks/verify.py) compare independent equality patterns of cyclic words with the first-order enumeration. They count gluings of rooted polygons and compare the leading constants with the map formulas of [Bernardi and Chapuy](https://arxiv.org/abs/1006.5172). The [first-order checks](../checks/first.py) compare chain transfers with direct labelings and test the leading coefficients by rational finite differences at degree $102$. The asymptotic comparison has a numerical tolerance. The [degree-two checks](../checks/degree_two.py) enumerate matching products, test the alternating component counts and recover the leading divisor weights by exact differences.

[Friedman and Kohler](https://arxiv.org/abs/1911.05705) give expansion theorems for walk types. The [related draft on exterior bases](https://github.com/vltanh/network-science-open-questions/blob/b30e4b92736f4648e5ec5de241ade14c8ff868c1/answers/packages/friedman2008.6-bases/docs/paper.pdf) treats ordinary permutation bouquets. Priority for the general cutoff, square-root extraction and leading terms remains open to review.
