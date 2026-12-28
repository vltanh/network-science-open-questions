# Formal statements and scope

The [Challenge](../lean/palomar/StoppingBasis/Challenge.lean) and [Solution](../lean/palomar/StoppingBasis/Solution.lean) use the namespace `StoppingBasisChallenge`. The library is under [StoppingBasis](../lean/StoppingBasis). [Proof dependencies](paper_routes.tsv) use labels in the [manuscript](paper.pdf).

The weight `weight n m` is $b_m$ at a positive edge index. The finite identity uses rational coefficients. Its complex version follows by linearity. The convolution `conv` uses exponential coefficients. In `primeSum` the vertex powers are absorbed into the array. For the shift from $s$ to $p+s$, the arrays include the factor $s^{-2m}$ and the scalar is $1/s$.

In `descent`, $K$ and $A$ map into the field $L$. The specialization from $A$ to $S$ is applied to $W$. Nonvanishing of the determinant of $C$ is an intermediate step. The conclusion gives the unique preimage over $K$ of the specified solution over $L$. In `noTail`, the functions `diff` and `drift` give the coefficients at $x^{\gamma+j}$ of the operators $D$ and $A_s$ on one exponent coset.

| Manuscript | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `telescope` | The weighted finite sum telescopes to its endpoints for rational sequences. |
| Lemma 2 | `productProbe` | Exponential convolution in prime characteristic at p and p+1 uses only the indicated endpoint terms. |
| Lemma 3 | `forestProbe` | The initial coefficient hypotheses imply the forest product shift at p+1. |
| Lemma 4 | `primeJump` | Adding the shift by p to an array subtracts its constant coefficient from the prime sum. |
| Lemma 5 | `scaledJump` | A shift multiplied by a scalar gives the corresponding multiple of the missing coefficient. |
| Lemma 6 | `weightedDet` | Distinct nodes and nonzero column weights give a nonzero Vandermonde determinant. |
| Theorem 7 | `descent` | The normalized matrix identity gives unique descent of a solution to the coefficient field. |
| Lemma 8 | `pole` | The leading pole coefficient is nonzero for a derivation of order zero or one. |
| Lemma 9 | `linearFactor` | A linear factor at a nonzero scalar can be removed simultaneously from the paired equations. |
| Lemma 10 | `noTail` | Within any exponent coset the coupled homogeneous equations force both Laurent rows to vanish. |
| Lemma 11 | `noConstant` | A finite Laurent sequence satisfying the moment recurrence with constant output must vanish, as must the output. |
| Lemma 12 | `pivotBijective` | Adjacent positive columns and a complementary first column give a bijection of polynomial rows. |
| Theorem 13 | `basis` | The diagonal pivot hypotheses imply bijectivity of the assembly map. |
| Theorem 14 | `response` | Local linear tests of the given columns yield the finite binomial transform of their distinguished coordinates. |
| Theorem 15 | `nullspace` | Under the order, image, locality and pivot conditions, vanishing of all positive tests is equivalent to a unique expansion with zero distinguished coordinates at positive levels. |

## Limits of the formal results

A `Row` is a finitely supported function of the $w$ exponent. A `Series` assigns a row to every nonnegative tree degree. Theorems 13 through 15 work over any field. The map `assemble` truncates the sum at the requested degree. For Theorem 13 the predicate `pivot` is required at every degree. Theorems 14 and 15 require `localTest`, the values `images` and vanishing of lower rows in each column. Theorem 15 requires the pivot condition as well. Tests of nullity start at $n=1$.

The main theorem applies these statements to a specific stopping transform. Specialization to prime fields, the derivative congruence at general shifts, construction of the differential system and its matrix, the finite inversion and pole analysis are manuscript arguments. The application of the Laurent obstructions, cancellation of rational denominators, degree bound and verification of the completed basis hypotheses are in the manuscript. The [finite checks](../checks/verify.py) test the formulas on exact examples.
