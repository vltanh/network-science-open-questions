# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/ExcursionMax/Challenge.lean) · [Solution](../lean/palomar/ExcursionMax/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `ExcursionMax`. The comparison namespace is `ExcursionMaxChallenge`. In the inversion argument, `p n` is the mass at the integer count `n`, `moment p j` is the binomial moment $b_j=m_j/j!$, and `cdfSum p k` includes the term at $k$. The real-valued sequence `y` in the product bound denotes log weights.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `split` | Parameter shift for the drift penalty. |
| Lemma 2 | `monotonicity` | Order of the penalty in total length. |
| Lemma 3 | `tilt` | Quadratic bound for the tilt exponent. |
| Lemma 4 | `drift` | Cubic growth at fixed parameter. |
| Theorem 5 | `envelope` | Exponential majorant on finite lists. |
| Lemma 6 | `alternating` | Exact remainder for a positive count. |
| Theorem 7 | `truncation` | Inversion error for countably supported nonnegative masses with finite binomial moments. |
| Theorem 8 | `inversion` | Absolute series for the mass at zero under a factorial moment bound. |
| Lemma 9 | `cutoff` | Product mass lost by discarding lengths. |
| Lemma 10 | `cells` | Bounds for the exponential factor using interval endpoints. |

The stochastic representation, excursion conditioning, integral calculations, height law, spectral expansion and computation of the convolution terms are manuscript arguments. Theorem 8 requires the moment hypotheses explicitly. Its proof uses absolute convergence to establish the Lean `HasSum` conclusion.
