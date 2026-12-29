# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/QuasiScale/Challenge.lean) · [Solution](../lean/palomar/QuasiScale/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `QuasiScale`. The Boolean argument to `cycle` is true for the quasi rule. The product norm on deviations of the mutual and asymmetric entries is the maximum norm.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `singular` | Positive start, first update and vanishing absent arc complement. |
| Theorem 2 | `derivative` | Fixed point, Fréchet derivatives and local positivity of the printed homogeneous cycles. |
| Lemma 3 | `regularBound` | Norm estimate with an explicit derivative error. |
| Lemma 4 | `quasiBound` | Cone invariance and norm estimates for the quasi step. |
| Theorem 5 | `reversal` | Geometric bounds and admissibility at every iterate. |
| Theorem 6 | `slower` | Convergence and vanishing ratio of ordinary to quasi error. |
| Lemma 7 | `residue` | Linear invariant for block contrasts. |
| Lemma 8 | `drift` | Telescoping estimate under transverse contraction. |

The graph realizations, reduction to these maps, likelihood argument and the two-type construction beyond the numbered lemmas are manuscript proofs. So are the statements on other conventions. The [exact checks](../checks/scaling.py) evaluate the margins and first variations separately. A numerical illustration tests the displacement but gives no proof of convergence.
