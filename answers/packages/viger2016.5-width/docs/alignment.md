# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Isolation/Challenge.lean) · [Solution](../lean/palomar/Isolation/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Isolation`. The inequalities use real weights and explicit hypotheses. The outside degree identity uses a finite type. The sample size exponent in the cancellation is a natural number.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `balance` | Identity for outside leaves and excess degrees. |
| Lemma 2 | `transport` | Sum comparison for a matrix of moves with row and column bounds. |
| Lemma 3 | `splitGain` | Gain for moving an outside degree two label into the core. |
| Lemma 4 | `sample` | Cancellation of the size factors for a sampled set. |
| Lemma 5 | `truncate` | Deviation bound after truncation of a balanced sample. |
| Lemma 6 | `deletion` | Residual factor in the forest ratio for nonempty complement. |
| Lemma 7 | `removeTrees` | Induction step from a marked tree bound. |
| Lemma 8 | `width` | Strict width test from counts of connected and disconnected realizations. |
| Lemma 9 | `separated` | Pool size after excluding nearby labels. |
| Lemma 10 | `obstruction` | Fraction bound from the lower counting comparison. |

The main result is a manuscript proof. It uses the pairing enumeration, bounds on move multiplicities, concentration for sampling without replacement, Janson's simplicity criterion, estimates for the kernel and a spanning tree construction. The Lean results check finite steps with these inputs supplied where needed. The exact Python checks compare core enumeration with a recursion over connected components and evaluate the forest and switching ratios.

For unbounded degree second moments the core may concentrate its excess on very few vertices. A proof for that setting would need a replacement for the bounded degree transfers and control of the conditioning on simplicity.
