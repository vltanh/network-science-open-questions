# Formal scope

The [manuscript](paper.pdf) gives the cycle indicator expansion and the joint generating function. See the [Challenge](../lean/palomar/CycleExpansion/Challenge.lean) for the formal statements and the [proof routes](paper_routes.tsv) for dependencies.

| Manuscript | Lean result | Statement |
| --- | --- | --- |
| Lemma 1 | `cover` | Bound a family covered by short lists. |
| Lemma 2 | `packing` | Pack nonconflicting occurrences. |
| Lemma 3 | `arrows` | Compare falling factorials in the embedding weight. |
| Theorem 4 | `exponential` | Deduce an exponential moment from a factorial tail. |
| Lemma 5 | `omitted` | Bound the terms omitted from the occurrence product. |
| Theorem 6 | `truncation` | Bound the expectation error for complex marks. |
| Lemma 7 | `rankBound` | Bound the size of the forest complement. |
| Lemma 8 | `decorations` | Charge remaining copies to edges outside a forest. |
| Theorem 9 | `poisson` | Sum the falling factorial weighted exponential series. |
| Lemma 10 | `gap` | Separate subcritical values of an antitone function from a threshold. |
| Lemma 11 | `windows` | Iterate a bound on walks of a fixed length. |
| Lemma 12 | `repeats` | Compare rates for repeated chains. |
| Theorem 13 | `firstOrder` | Recover an exponential term by a normalized tail sum. |
| Lemma 14 | `primitive` | Take a discrete primitive in the Newton basis. |
| Theorem 15 | `principal` | Recover the principal polynomial at the original error scale. |

## Hypotheses and interpretation

The finite truncation theorem assumes a nonnegative weight for each outcome and a factorial upper bound for the tail of its occurrence count. It controls the expected contribution of the terms omitted in the product expansion, for arbitrary complex marks satisfying the stated bound. The weight multiplying the product can be any bounded complex function, so it can count a specified set of paths.

The exponential summation theorem uses one complex variable and the falling factorial basis. The gap lemma is for a coordinatewise decreasing real function on a finite product of natural numbers. Chain lengths start at one after adding one to each coordinate. The principal term theorem uses the Newton basis and real sequences on nonnegative integers. The power bound on the iterated difference is an explicit hypothesis. The Lean primitive identity uses total division and the proof of recovery uses a positive leading rate.

## Manuscript arguments

The probability estimate for packing disjoint cycles, graph interpretation of the ranks, core classification and multiplicity formula, the expansion of the injective count, uniform error bounds, selective interval test, subdivision and transfer matrices, summation over words, conditioning and examples are manuscript proofs. The graph application of the gap lemma and the estimate on the iterated difference are among these arguments. The formalization does not certify the main expansion as a whole.

The [finite tests](../checks/verify.py) enumerate independent permutations and subsets of occurrences. Canonical names under vertex permutations permit direct comparison with the multiplicities of the path patterns. Tests include overlapping loops, a directed transposition, parallel edges, detached cycles with a nontrivial automorphism group, and a joint generating function on fixed points. The selective test uses positivity of the solution of $(3I-H^2)x=\boldsymbol1$ for the visited turn matrix. Below radius $\sqrt 3$ the inverse series supplies such a solution. Conversely a positive solution implies $H^2x<3x$, so positive diagonal scaling bounds the spectral radius strictly below the threshold.

## Context and further questions

Friedman discusses the obstacle to order truncation for cycles in Section 9. Friedman and Kohler handle positively generated indicator classes for certified traces. The labelled Poisson approximation of Johnson and Pal explains the leading cycle factor. The present draft uses factorial tails and a bound on the size of the remaining selected family to keep all orders and the selective trace together. Priority and expert review remain open. A further problem is to allow the marked cycle lengths to grow with the number of sheets. The conflict bound and order truncation constants currently depend on their maximum length.
