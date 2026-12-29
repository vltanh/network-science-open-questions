# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Shrink/Challenge.lean) · [Solution](../lean/palomar/Shrink/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Shrink`. The arrays `x` and `y` list weights at the internal vertices, with zeros for absent edges. The direct edge is separate. In `triangle`, the first arguments are half-star capacities. The hypothesis on `e` in `smallBlock` concerns the particular block under consideration.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `witness` | The singleton test is a disjunction of direct and witness bounds. |
| Lemma 2 | `shortfall` | Loss equals the sum of positive differences. |
| Lemma 3 | `reject` | Large total loss forces strict rejection. |
| Lemma 4 | `accept` | A bound on deficient columns suffices for acceptance. |
| Lemma 5 | `dominated` | Column domination gives equality with the first star. |
| Theorem 6 | `screen` | A subset sum certifies failure after combining a disjoint set of columns with the remaining row entries. |
| Lemma 7 | `smallBlock` | A positive gap and a quadratic capacity bound imply a size bound. |
| Lemma 8 | `merge` | A merger along an eligible edge cannot increase the smaller gap. |
| Lemma 9 | `permanent` | Edge eligibility persists as incident hub capacities grow. |
| Lemma 10 | `outside` | A small witness fails and the remaining test reduces to thresholds. |
| Lemma 11 | `congestion` | The row and column loads control total routing through a specified edge. |
| Lemma 12 | `locate` | Interval containment bounds a count. |
| Lemma 13 | `envelope` | A weighted sum is bounded by splitting off exceptional cases. |
| Lemma 14 | `decay` | Adding a Bernoulli trial contracts the factorial average. |
| Theorem 15 | `twoValues` | Path shortfalls and degree margins restrict the total flow count to adjacent integers. |

Theorem 15 takes the rule for calling a flow as a hypothesis on a finite sequence. Establishing that rule along the algorithm, the random graph estimates, transfer to asymptotic expected running time, the comparison with Gomory–Hu and evaluation of the index are manuscript proofs. The [diagnostics](../checks/shrink.py) test finite instances independently.
