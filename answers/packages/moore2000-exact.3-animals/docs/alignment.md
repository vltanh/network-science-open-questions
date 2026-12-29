# Formal estimates for the stopped series

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/LatticeSeries/Challenge.lean) · [Solution](../lean/palomar/LatticeSeries/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The statements use `LatticeSeriesChallenge` and the proofs use `LatticeSeries`. Formal series are over the reals. In the finite mixture `mix J w t`, the set `J` indexes the sizes, `w` gives probabilities, and `t` gives the Poisson rates. The function `rate` is the derivative of `mix`. The predicate `extremal` expresses the fixed point condition and the inequality above the largest root used in the estimate.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `recurrence` | Differentiation gives a triangular recurrence for the exponential coefficients. |
| Lemma 2 | `frontier` | A finite exploration with small expected frontier bounds a truncated mean. |
| Theorem 3 | `bracket` | The truncated crossing and its frontier correction enclose the true threshold. |
| Lemma 4 | `scalar` | A Poisson survival probability controls its derivative. |
| Lemma 5 | `dispersion` | The weighted square dominates the square of the weighted mean. |
| Lemma 6 | `curvature` | The Poisson derivative bound passes to mixtures. |
| Lemma 7 | `diff` | Finite Poisson mixtures have an explicit derivative. |
| Theorem 8 | `stability` | The residual above the largest survival root bounds the error in its square. |
| Theorem 9 | `error` | Killing and capping the tail give a uniform error certificate. |

The frontier lemma assumes a finite decomposition of a truncated expectation with conditional bounds on the undiscovered part. The threshold theorem assumes the crossing inequalities and lower slope proved for the exploration polynomials in the paper. The fixed point error theorem assumes the capped root and the residual equation at the larger root. Lean proves the mixture derivative and the residual bound through tangency.

The manuscript supplies the lattice geometry and exploration, stochastic coupling, Lagrange inversion step, verification of the threshold hypotheses, uniform exponential convergence, giant identification and rational implementation. These parts and the numerical tables are outside the comparator.
