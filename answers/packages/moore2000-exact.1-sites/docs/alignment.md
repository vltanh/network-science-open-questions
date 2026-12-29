# Formal coefficients of the site law

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/SiteClusters/Challenge.lean) · [Solution](../lean/palomar/SiteClusters/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The statements use namespace `SiteClustersChallenge` and the proofs use `SiteClusters`. The series have real coefficients. The variable `s` stands for the intensity $\lambda$, `scaled s` for $\exp(sx)$, `base a q` for $ax/(1-qx)^2$, and `prim` for the primitive $J$. The index `j` is $r-1$ in the finite sum.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `atZero` | Substitution at a series with zero constant preserves the constant term. |
| Lemma 2 | `peel` | Removing the constant term reduces the substitution order by one. |
| Lemma 3 | `step` | The coefficient identity for the induction follows by differentiating a product. |
| Theorem 4 | `lagrange` | Lagrange inversion for a formal power series evaluated at an implicit argument. |
| Lemma 5 | `primitive` | The primitive has no division by the shortcut rate. |
| Lemma 6 | `powers` | A power of the shortcut factor rescales its exponential. |
| Theorem 7 | `compound` | The coefficient at the implicit argument equals a direct primitive coefficient. |
| Lemma 8 | `convolution` | Local cluster powers have negative binomial coefficients. |
| Theorem 9 | `summation` | Substituting the local generating function into the primitive gives the finite sum. |
| Theorem 10 | `distribution` | The closed site probabilities are the coefficients of the implicit equation. |

The predicate `equation` writes the exponential in equation (1) as $\exp(-sp)\exp(s(H-(1-p)))$. The outer factor of the variable forces zero constant in the argument of `base`, so the equation itself imposes $H(0)=1-p$. Lean derives the site formula for any solution, including the coefficient at zero. The result specializes to $q=1-(1-p)^k$ and $s=2k\phi$ without a positivity assumption.

The manuscript gives the existence and uniqueness argument, the probability interpretation, the mass at finite sizes, partition inversion on the ring and the uniform error estimate. These arguments are outside the comparator. The finite tests examine examples and do not certify asymptotic bounds.
