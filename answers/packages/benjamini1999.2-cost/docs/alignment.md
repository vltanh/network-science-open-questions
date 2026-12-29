# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/FiberBound/Challenge.lean) · [Solution](../lean/palomar/FiberBound/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/FiberBound/Defs.lean) specify the possible piece counts, the local edge count with charges and the budgets for a finite set and a partition. The parameter $u$ is the charge per directed tree edge whose port at its parent is contained in the parent piece.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `piece` | Bound each local contribution and prove strictness at a root. |
| Lemma 2 | `projected` | Sum the local inequalities using the balance of incoming and outgoing charges. |
| Lemma 3 | `singleBudget` | Convert the first budget into an edge bound per vertex. |
| Lemma 4 | `singleBall` | Compute the limiting ratio of edges to vertices for the chosen sets. |
| Lemma 5 | `partition` | Bound the sum of budgets over any partition into positive piece sizes. |
| Lemma 6 | `transport` | Prove the invariance identity for real sums by the inversion bijection. |
| Lemma 7 | `cuts` | Evaluate the expected degree expression in the deletion parameter. |
| Theorem 8 | `separation` | Prove the strict numerical gap and positivity of the edge-isoperimetric expression. |

Lemma 1 treats a proper piece, a full nonroot piece and a full root. Lemma 2 assumes the equality of the total outgoing count and the incoming indicators. Lemma 6 uses real infinite sums. In the probabilistic application both sums are finite by the change of variables and bounded outgoing mass.

The manuscript treats the free product normal form, the tree and its ports, the translation of the counting hypotheses to finite sets, the cluster mass transport and the invariant law approaching the bound. These applications are outside the Lean statements. The [exact tests](../checks/fibers.py) examine local configurations and the construction on the finite graph used for the cover.
