# Formal statements and scope

The [Challenge](../lean/palomar/ExcessFraction/Challenge.lean) and [Solution](../lean/palomar/ExcessFraction/Solution.lean) use the namespace `ExcessFractionChallenge`. See the [library](../lean/ExcessFraction), [proof dependencies](paper_routes.tsv) and [manuscript](paper.pdf).

## Definitions

The inputs $f,q,x$ and the states $(a,b)$ of the integral fraction are real. `ratio` is $f((qa+b)x)/f((a+b)x)$. The real logarithm in Theorem 1 means $\log|f(x)|$ at the stated nonzero input. Theorem 2 assumes the Taylor sum as a `HasSum` at the given point. Theorem 4 needs nonvanishing only at the endpoints, since the denominator inside the integral is constant.

In `passage q m y`, $m$ is the number of levels left including the current one, and $y$ is the argument at this level. The state $m=0$ forbids entry above the cutoff. At height $i$ the value for $m=N+1-i$ with argument $q^i y$ is the scaled quotient $X_i$. Theorem 3 sets $q=1$ and $y=1/e$, so $e(1-X_0)$ is exactly the error for the unscaled root.

The function `cut K d n x` is the coefficient $L_{d,n}(x)$ for an arbitrary state type and operator $K$. The operator acts on each coefficient separately, and `reciprocal` forms the formal inverse of one minus the variable times the input series. At the integral transition `branch`, positivity applies to the entire nonnegative quadrant. The scalar transition `scalar` uses the next index at each step.

The pair in Lemma 9 uses $C_m,S_m$ from its proof. The functions `residual` and `test` are $R_m$ and $P_m$. A `Rule` assigns nonnegative weights and nodes in $[0,1)$ to an arbitrary finite type. There is no normalization requirement. The transform is `value`. The function `shrink (N+2)` is $\beta$.

## Statement map

| Manuscript | Lean | Content |
| --- | --- | --- |
| Theorem 1 | `point` | The derivative of the scaled logarithm equals the root quotient times the loop factor. |
| Theorem 2 | `discrete` | Given the Taylor sum and nonvanishing along the orbit, the root quotient obeys the discrete fraction identity. |
| Theorem 3 | `sharp` | The rational height cut at the critical point has error between the stated reciprocal bounds. |
| Theorem 4 | `quotient` | The pantograph equation and nonvanishing at the endpoints give the integral fraction. |
| Theorem 5 | `stable` | At every depth at least the degree, the coefficient agrees with its diagonal value. |
| Theorem 6 | `expansion` | The stabilized coefficients satisfy the reciprocal recurrence at all states. |
| Theorem 7 | `branchNonneg` | The integral cuts have nonnegative coefficients on the nonnegative quadrant. |
| Theorem 8 | `scalarNonneg` | Scalar cuts with nonnegative weights have nonnegative coefficients. |
| Lemma 9 | `fejer` | The squared sine quotient satisfies both envelope bounds. |
| Lemma 10 | `matching` | Equality of moments through the cutoff degree gives equality on the test polynomial. |
| Theorem 11 | `comparison` | The one-sided endpoint error is bounded by a resolvent difference for the first rule. |
| Lemma 12 | `tree` | The tree equation has the stated quadratic endpoint bound on the unit interval. |
| Theorem 13 | `endpoint` | The moment comparison and tree majorant imply the error bound at inverse depth. |
| Theorem 14 | `factorial` | A finite probability of at least the given mean supplies the factorial lower bound. |

## Quantifiers and limits

Theorem 11 is one-sided. Theorem 13 takes $T$ and the majorant on the first rule as hypotheses. Theorem 14 quantifies over finite probabilities with the specified lower bound on the mean. Its conclusion holds at $r=0$ including $z=0$.

The manuscript identifies the multigraph series and inversion polynomials, verifies the Taylor identity and zero-free domain for the deformed exponential, and passes from the critical discrete calculation to the closed disk. It constructs the Hilbert space representations, extends the finite estimate by integration, proves sharpness for the scalar fraction, constructs the probability submeasure and derives the divergent excess series and Borel integral. The [checks](../checks/verify.py) compare coefficients and approximants in finite examples.
