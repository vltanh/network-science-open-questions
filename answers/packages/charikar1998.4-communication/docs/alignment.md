# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/TreeDemand/Challenge.lean) · [Solution](../lean/palomar/TreeDemand/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library lives in `TreeDemand`. Comparison targets have the corresponding names in `TreeDemandChallenge`. The comparison covers the numbered statements.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `localPrice` | Lower bound on the price of the oriented demand pattern at arbitrary labels. |
| Lemma 2 | `attain` | Binary end labels and the specified auxiliary labels attain the bound, with opposite rewards summing to the cut indicator. |
| Lemma 3 | `decode` | A reading bounds terminal and ordinary prices after charging the parents of nonroot terminals. |
| Lemma 4 | `chargeBound` | Aggregate parent charge is at most two. |
| Lemma 5 | `edge` | The two orientations on an injective tuple account for its cut indicator and charges. |
| Theorem 6 | `aggregate` | The total error on a finite family of tuples is bounded by the maximum appearance count times twenty-four. |
| Lemma 7 | `loss` | The cost estimates imply the stated L-reduction constants for the cubic source. |
| Theorem 8 | `gap` | The numerical ratio transfer for a general source includes the replication error. |

A `Reading V` has ordinary vertex type `V` and terminal type `Label`, which is `Fin 3`. The parent map acts on their disjoint union. The local inequalities use natural numbers for the distances `a` and `b`. Only the parent, label and short-path properties from Section 3 are assumed. A realization by a tree is unnecessary for these implications. Both price statements are proved by finite decision on the label set.

An index in `E` denotes a copied edge occurrence. Its tuple has source vertices at positions 0 and 1, first auxiliary pair at positions 2 and 3 and second auxiliary pair at positions 4 and 5. Theorem 6 applies even when different tuples share auxiliary vertices, provided the same appearance bound holds. The reduction itself uses private auxiliary vertices. Costs in Lemma 7 and Theorem 8 are real and include the positive background demands.

The reduction from maximum cut, verification of the local hypotheses for host trees, complexity bounds, optimality comparison via canonical trees and invocation of published hardness results are manuscript arguments. The Lean statements by themselves do not assert complexity-theoretic hardness.
