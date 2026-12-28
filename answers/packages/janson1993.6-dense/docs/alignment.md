# Formal statements and scope

The [Challenge](../lean/palomar/DenseMoments/Challenge.lean) and [Solution](../lean/palomar/DenseMoments/Solution.lean) use the namespace `DenseMomentsChallenge`. The library is under [DenseMoments](../lean/DenseMoments). [Proof dependencies](paper_routes.tsv) use labels in the [manuscript](paper.pdf).

In the library, `trees`, `missing`, `vertices` and `edges` mean $u,w,v,b$ in equation (2). The arguments $c,q$ are real. The rational identities require only their displayed denominators to be nonzero. They specialize to the manuscript at $c>1$ and the root $0<q<1$ of $qe^{-q}=ce^{-c}$. The functions `degreeVar`, `sizeVar`, `rate` and `slope` denote $A,B,\alpha,s$, respectively. The entries of equation (15) are explicit scalar functions. Lemma 12 is the quadratic form criterion on a pair of real coordinates.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `centers` | The proposed centers agree with the excess and deficiency expressions and the kernel edge count. |
| Lemma 2 | `pendant` | The binomial expansion selects a subset of the pendant trees at a vertex. |
| Lemma 3 | `deficit` | A pair of bounds controls the logarithm from the unsampled endpoints. |
| Lemma 4 | `tailStep` | An exponential inequality bounds the growth factor in the finite tail. |
| Lemma 5 | `summation` | A geometric majorant bounds the difference between two convergent series. |
| Lemma 6 | `scaling` | The edge and vertex constraint cancels the scaling powers in the coefficient tilt. |
| Lemma 7 | `balance` | The degree and size means at the tilts satisfy their balance identities. |
| Theorem 8 | `fourier` | Pointwise convergence of complex integrands with a common Gaussian envelope gives the Gaussian transform. |
| Lemma 9 | `reduction` | The determinant of the symmetric precision matrix reduces to the displayed expression in the slopes. |
| Lemma 10 | `slopes` | The weighted linear and quadratic combinations of size slopes simplify in the tilt parameters. |
| Theorem 11 | `determinant` | The precision determinant equals c divided by the product of x, u, v, A and B. |
| Lemma 12 | `positive` | Positive determinant and positive variance rates and coordinate means imply positivity on all nonzero vectors. |
| Lemma 13 | `localMass` | A local lower bound and a target mass bound control the absolute sum of differences. |
| Theorem 14 | `totalVariation` | Eventual uniform lower estimates on central sets that exhaust the comparison laws imply convergence in total variation. |
| Theorem 15 | `productLaw` | Separate lower bounds for three multiplicative factors suffice for convergence in total variation. |

## Limits of the formal results

Theorem 8 assumes almost everywhere strong measurability for each integrand, pointwise convergence on the real line and a Gaussian bound valid at every point. The phase parameter is real, the Gaussian has a negative quadratic coefficient and the integral is with respect to Lebesgue measure. The manuscript verifies the hypotheses after scaling lattice inversion.

Theorems 14 and 15 take sequences of finite spaces and an arbitrary family of central sets indexed by natural numbers. For each fixed index and each positive error tolerance the local bounds must hold eventually. For each tolerance some index must capture the requisite comparison mass eventually. In the application, comparison mass outside the finite support and central set is grouped in one extra cell.

The main theorem uses the graph reduction, the expansion over pendant trees, estimates of the coefficients and tails, moment formulas, Fourier bounds and Stirling approximations in the manuscript. Its joint normal and product Poisson conclusions and the resulting mean estimates depend on those arguments. The [finite checks](../checks/verify.py) test enumeration and mean identities independently.
