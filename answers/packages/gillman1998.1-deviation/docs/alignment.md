# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Occupation/Challenge.lean) · [Solution](../lean/palomar/Occupation/Solution.lean) · [Proof dependencies](paper_routes.tsv)

Finite path laws use the same finite support, with zero-weight paths omitted. The function `mass` sums a vector on an event. The function `cost` evaluates relative entropy of the second law relative to the first. The symbol `act` denotes a matrix acting on column functions and `noise` denotes the stationary mean of conditional squared deviations.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `window` | Transfer an exponential tilt on a finite set using a central window and its second moment. |
| Theorem 2 | `changeLaw` | Transfer an event between positive probability laws using a relative entropy budget. |
| Lemma 3 | `rowCost` | Bound the weighted logarithmic cost of an affine row perturbation by its variance. |
| Lemma 4 | `rowDrift` | Express the row cost estimate through the change of the conditional mean. |
| Lemma 5 | `meanShift` | Identify the perturbation of the mean of a Poisson residual with conditional noise. |
| Lemma 6 | `transient` | Bound the scalar geometric sum of a centered spectral mode, including minus one. |
| Theorem 7 | `quadratic` | Derive the quadratic probability inequality from the stated probability and entropy hypotheses. |

Theorem 7 assumes the tilted probability and the entropy budget. Equations (3) to (6) and the application to graph walks in (1) use manuscript arguments to verify these hypotheses. In particular the comparison does not include the construction on path space, spectral estimates on operators, the chain rule, feasibility, the asymptotic arguments or the examples. The scalar weights and matrix identities are valid without an aperiodicity assumption.
