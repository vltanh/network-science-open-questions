# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/SpinLimits/Challenge.lean) · [Solution](../lean/palomar/SpinLimits/Solution.lean) · [Dependencies](paper_routes.tsv)

The library namespace is `SpinLimits` and the comparison namespace is `SpinLimitsChallenge`. The mesh is indexed from $j=2$ by using the natural number $n=j-2$. The predicates `Concentrated` and `Corner` state the geometric lower bounds of Section 5. The predicate `Obstruction` allows either condition on the appropriate derivative. Mathlib assigns zero to the derivative when differentiability fails.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `refineCell` | Algebra of subtracting the parent prediction. |
| Lemma 2 | `orthogonal` | Diagonal evaluation of the finite covariance form. |
| Lemma 3 | `decayRate` | Range of the geometric variance ratio. |
| Lemma 4 | `nonGaussian` | A subquadratic bound excludes a positive Gaussian log moment generating function. |
| Lemma 5 | `lengthKernel` | Overlap of translated windows. |
| Lemma 6 | `zoom` | The geometric meshes tend to zero. |
| Lemma 7 | `quotients` | Convergence of left and right difference quotients at a differentiability point. |
| Lemma 8 | `cylinders` | A lower bound from matching digits prevents differentiability. |
| Lemma 9 | `hinge` | Exact slope difference for a linear hinge plus affine term. |
| Lemma 10 | `kink` | A positive lower bound on the slope difference prevents differentiability. |
| Lemma 11 | `notPower` | The derivative obstruction rules out a power law. |
| Lemma 12 | `oscillation` | A normalized profile with the obstruction is nonconstant. |
| Theorem 13 | `divergent` | A sequence realizing the phase limits cannot converge under the derivative obstruction. |

The formalization checks deterministic results. The grid, stochastic coupling, variance computation, matching-digit probabilities, Fourier and moment estimates, and transfer to convergence in law remain manuscript arguments. Theorem 13 takes the phase limits and derivative obstruction as hypotheses.
