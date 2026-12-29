# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/WideFlow/Challenge.lean) · [Solution](../lean/palomar/WideFlow/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `WideFlow` and the comparison namespace is `WideFlowChallenge`. A Boolean labelling records side membership. Each edge is represented once as an ordered pair. The definitions `edge` and `boundary` give binary indicators with integer values. The function `switch` flips a finite set. A `closedError` hypothesis on every edge expresses the local conditions in Lemma 6. The predicate `stable` is inequality (7) of the manuscript. The predicate `masks` expresses closure under neighbours in a host set.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `deficit` | Positive margin from a mark bound for degrees at least four. |
| Lemma 2 | `cubic` | Positive margin from the separated-mark bound in degree three. |
| Lemma 3 | `transfer` | Ratio comparison given the mass bounds. |
| Lemma 4 | `crossed` | Exponent saved by distinct crossing pairs. |
| Lemma 5 | `motion` | Movement telescopes against cut decrease. |
| Lemma 6 | `edgeChange` | Correcting a closed error on one edge gives a signed boundary term. |
| Theorem 7 | `gain` | Summed change of cut on a closed error set. |
| Theorem 8 | `marks` | Stability, signed boundary and sparsity imply the mark bound. |
| Lemma 9 | `hiddenTree` | A tree exchange with the indicated costs strictly improves the cut. |
| Lemma 10 | `rounding` | The imbalance penalty bounds the final additive error. |
| Lemma 11 | `isolation` | The protected vertices are closed in the enlarged host. |

The application of Lemma 3 to planted outcomes and the probability estimates for those masses are manuscript arguments. Theorem 8 takes the lower bound on the signed boundary sum as a hypothesis. The vector approximation, flow termination and its conversion to stability, the estimates on component sizes, and the algorithms for balancing and exact recovery are outside the Lean claims.
