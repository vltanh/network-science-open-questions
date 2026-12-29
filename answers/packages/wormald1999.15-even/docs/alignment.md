# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/EvenFactors/Challenge.lean) · [Solution](../lean/palomar/EvenFactors/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The [definitions](../lean/EvenFactors/Defs.lean) give the even-unit insertion factor, the tilted overlap mean and variance, the curvature expression and the definitions of contiguity and conditional projection.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `completion` | Evaluate the recurrence for inserting even units. |
| Lemma 2 | `tilt` | Prove positivity and the two group bounds on the tilted overlap variance. |
| Lemma 3 | `strictGap` | Prove that the curvature expression is strictly less than the reciprocal variance. |
| Lemma 4 | `gaussian` | Evaluate the mean, variance, curvature product and squared Gaussian constant. |
| Lemma 5 | `pathData` | Compute the limiting fractions of contracted units and odd units from the proposed overlap proportions. |
| Lemma 6 | `parityPower` | Simplify the completion exponent. |
| Lemma 7 | `traceRecurrence` | Solve the recurrence for the traces of powers of the color matrix. |
| Lemma 8 | `logMoment` | Identify the algebraic expressions for the logarithmic second moment and the short-cycle sum. |
| Theorem 9 | `projection` | Prove that mutual contiguity passes through conditioning and projection when the conditioning probabilities converge to positive limits. |

Theorem 9 treats event weights on all subsets of varying spaces. Its proof requires only convergence of the denominators to positive limits. Probabilities on the finite pairing spaces meet this framework.

The pairing counts, insertion bijection, differentiation identifying the curvature expressions, concentration, local limit calculation, weighted shared cycles, asymptotics of the generating functions and application of small subgraph conditioning are manuscript proofs. The Lean statements do not assert contiguity of the particular random graph models.

The [exact checks](../checks/parity.py) compare unrestricted enumeration with calculations using the overlap types and a direct enumeration of the shared pairs. They test zero cycle weights and fractional weights, the different laws of uniform even factors and matching unions, and cases where parity precludes any positive-weight factor.
