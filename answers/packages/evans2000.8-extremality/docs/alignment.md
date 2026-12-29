# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/HyperbolicIsing/Challenge.lean) · [Solution](../lean/palomar/HyperbolicIsing/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The Lean library treats the abstract estimates below. Its [definitions](../lean/HyperbolicIsing/Defs.lean) give the weighted mixed moment and the increment along a sequence of functions. Each listed result is proved independently.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `reveals` | Sum the mixed increments using vanishing cross terms and zero initial mixed moment. |
| Lemma 2 | `shells` | Bound the sphere sums from a product inequality and a comparison of suprema. |
| Lemma 3 | `visual` | Bound the endpoint value along a finite interval by twice the accumulated step cost. |
| Lemma 4 | `shadow` | Aggregate separator inequalities under near and far row estimates. |
| Lemma 5 | `descent` | Solve the directional recursion by induction at exponent six. |
| Lemma 6 | `schur` | Prove the finite matrix estimate via weighted Cauchy–Schwarz. |
| Lemma 7 | `barrier` | Deduce the continuation bound on a real interval from continuity and a quadratic estimate. |

Lemma 1 permits arbitrary real weights and functions satisfying the mixed moment hypotheses. Lemma 2 needs bounded ranges and only uses the stated inequalities. Lemma 3 uses indices along a path. The use of zero-based indices in the increment formula matches the exposure order.

The graph and spin model are treated in the manuscript. This includes the deductions from the correlation inequalities, verification of the hypotheses by geometric estimates, the passage from finite to infinite volumes and the coexistence and extremality conclusions. The [rational tests](../checks/ising.py) illustrate finite instances.
