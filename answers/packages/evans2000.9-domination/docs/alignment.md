# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/TreeOrder/Challenge.lean) · [Solution](../lean/palomar/TreeOrder/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In `TreeOrder`, `true` gives sign $+1$. The function `Garbles` requires a nonnegative stochastic matrix and its two conditional distribution identities. The input and output use the same positive scale. For the tree tables it is 16. The first manuscript row has Lean index 0. The sign of the last row in the paired table is the first leaf sign.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `filling` | Construct a common channel from a partial matrix by sending spare mass to deficits with a fair sign. |
| Lemma 2 | `testing` | Bound a target decision score by pulling the test through a channel for both signs. |
| Lemma 3 | `necessary` | Deduce a polynomial inequality from simulation of the paired table. |
| Theorem 4 | `reverseImpossible` | Exclude simulation in the opposite direction at each interior parameter. |
| Theorem 5 | `simulation` | Exhibit a channel for the signed tables under the sufficient squared-correlation condition. |
| Theorem 6 | `threshold` | Characterize simulation at all interior reliabilities by an integer inequality for the split depths. |

The formal statements use `massA`, `biasA`, `massB` and `biasB` from [Defs](../lean/TreeOrder/Defs.lean). The passage from independent flips on the trees to these tables, recovery of the full labeled observations within rows, path-event comparisons and endpoint descriptions are manuscript arguments. The [rational checks](../checks/orders.py) test those reductions on examples.
