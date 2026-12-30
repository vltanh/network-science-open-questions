# Edge algebra and Lean statements

The [manuscript](paper.pdf) treats the algebra of the universal covering tree and its finite quotient. The [Lean library](../lean/StarCorners) works over the complex numbers. Its abstract algebra may have zero unit. The realization map is unital.

| Manuscript | Declaration in `StarCorners` | Statement |
| :--- | :--- | :--- |
| Lemma 1 | `averageAgain` | Averaging on a finite star and setting other coordinates to zero is idempotent. |
| Lemma 2 | `incidence` | The composition of restricted star sums on a pullback is the iterated incidence sum divided by the product of the divisors. |
| Lemma 3 | `axisTest` | The diagonal projection and a matrix act irreducibly exactly when both off-diagonal entries are nonzero. |
| Lemma 4 | `normalize` | An irreducible idempotent partner admits the stated diagonal change of basis with a parameter different from zero and one. |
| Lemma 5 | `standard` | The normal pair consists of idempotents with the specified compression and irreducibility criterion. |
| Lemma 6 | `sandwich` | Every element of the generated algebra compressed by the first idempotent is a corner polynomial. |
| Lemma 7 | `scalarEval` | A corner polynomial on the normal pair evaluates to a scalar times the diagonal projection. |
| Lemma 8 | `detect` | At an allowed nonexceptional parameter the kernel of the first projection of the paired algebra is trivial. |
| Theorem 9 | `classify` | For a generating pair of idempotents, existence of a homomorphism with the specified images is equivalent to the scalar test outside the exceptional parameters. |
| Theorem 10 | `rootTest` | The roots of a monic relation of least degree are precisely the allowed parameters. |
| Lemma 11 | `scalarQuotient` | An algebra spanned by its unit admits a character exactly when its unit is nonzero. |
| Theorem 12 | `polynomialTest` | A zero or monic polynomial cuts out the nonexceptional parameters for realization. |
| Theorem 13 | `finiteTest` | The compressed eigenvector condition is equivalent to the equations for an intertwiner on the chosen subspace. |

The formal normal form starts with the first projection already diagonal. The manuscript supplies spectral interpolation, passage to the quotient by forbidden words and identification of that quotient with the hypotheses of the scalar test. The graph classification, rational walk calculation, convergence, finite cutoff, positive inner products, Schur multiplicities, Figure 8 and prescribed-degree constructions depend on manuscript arguments. The tests in [examples.py](../checks/examples.py) cover finite instances.

[Challenge](../lean/palomar/StarCorners/Challenge.lean) fixes the definitions and targets. [Solution](../lean/palomar/StarCorners/Solution.lean) supplies the proofs. The [dependency table](paper_routes.tsv) gives the references among the numbered results.
