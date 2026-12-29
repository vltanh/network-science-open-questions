# Reading the formal statements

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Frieze/Challenge.lean) · [Solution](../lean/palomar/Frieze/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The declarations below have namespace `FriezeChallenge` in the statement file and `Frieze` in the library. A chord with $n+1$ vertices uses point indices from zero through $n$ and edge indices from zero through $n-1$. The function `bd` implements the signed incidence map, `jump` the edge difference and `hop` the adjacency operator on edge indices, with zero boundary conditions. The sums use counting measure.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `parts` | The signed incidence map and edge difference are adjoint. |
| Lemma 2 | `dirichlet` | A positive comparison vector bounds the squared norm of incidence from above and below. |
| Theorem 3 | `chord` | Centered point values given by incidence obey the chord energy estimates. |
| Lemma 4 | `aggregate` | Common path constants pass to arbitrary finite sums. |
| Lemma 5 | `sine` | A sine vector at the maximal chord size satisfies the comparison condition on every shorter chord. |
| Theorem 6 | `optimal` | Centering alone suffices for both explicit trigonometric form inequalities, including singleton chords. |
| Theorem 7 | `comparison` | The form inequalities give the corresponding inequalities for the minimum Rayleigh quotients. |
| Lemma 8 | `copies` | Summing estimates over copies gives an enhanced bound for the common residual. |
| Lemma 9 | `splitSquare` | A weighted square inequality separates anchor values and deviations. |
| Theorem 10 | `chamber` | The residual and anchor bounds imply the variance estimate under the explicit size conditions. |
| Theorem 11 | `sharpness` | Given the variance estimate and a test function, the ratio of gaps obeys the claimed bound. |
| Theorem 12 | `reversal` | The explicit triangle kernels give the total variation distances at time five. |

The parameter `c` in the trigonometric comparison is $2\cos(\pi/m)$. Multiplying the Gibbs form by four converts the centered squared masses to $F(f)$. The predicate `IsGap` expresses a lower Rayleigh bound attained at positive variance. In the application the quotients are $4d$ times the usual gaps.

The manuscript identifies the lattice forms, evaluates their equality cases and derives the spectral, chi-squared and total variation interpretations. It proves the geometric realization of the chambers and the path estimates supplying the hypotheses of Theorems 10 and 11. The formal proofs of those theorems take the stated scalar bounds and variational hypotheses as inputs. The passage to the limiting ratio, the comparison without the adjacent coin and the warm mixture interpretation are manuscript arguments.
