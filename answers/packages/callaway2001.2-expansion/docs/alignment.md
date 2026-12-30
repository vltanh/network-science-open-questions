# Manuscript and Lean

The variable `a` is $\lambda=2\delta$, and `weight a k` is $b_k$ including $b_0=0$. In [Defs](../lean/ClusterLaw/Defs.lean), `equation` is the formal identity (5), `transfer a n k` has indices $0,\ldots,n+1$ and factors $M_1,\ldots,M_k$, and `law` is the complex series.

| Manuscript | Declaration in `ClusterLaw` | Scope |
| --- | --- | --- |
| Lemma 1 | `existence` | Existence as a real formal power series. |
| Lemma 2 | `flux` | Identity on coefficients of successive powers. |
| Lemma 3 | `passage` | One transfer row including the zero column. |
| Theorem 4 | `productLaw` | Ordered matrix product for each coefficient of each power through the cutoff. |
| Theorem 5 | `solution` | Equivalence of the formal equation and the matrix coefficient sequence. |
| Proposition 6 | `absorbed` | Final loss sum equals the scaled size bias. |
| Proposition 7 | `balance` | Remaining row mass plus the cumulative loss sum is one. |
| Theorem 8 | `moment` | Nonnegativity, summability of the first moment and its upper bound. |
| Theorem 9 | `truncation` | Uniform complex error bound for positive parameter and positive cutoff. |
| Theorem 10 | `differential` | Complex differentiability and equation (1) in the open unit disk for positive parameter. |
| Proposition 11 | `zeroParameter` | The complex series at parameter zero is the identity. |
| Lemma 12 | `renewal` | Renewal identity for the tail sequence. |
| Proposition 13 | `probability` | Nonnegative tails, summability and total mass at most one. |
| Theorem 14 | `extinction` | Exact scaled first moment, including equality at the critical parameter. |

The [Challenge](../lean/palomar/ClusterLaw/Challenge.lean) contains the comparison statements in `ClusterLawChallenge`. The [Solution](../lean/palomar/ClusterLaw/Solution.lean) proves them from the library. [Manuscript citations](paper_labels.tsv) and [audited proof dependencies](paper_routes.tsv) connect the numbered results to the proofs.

The analytic comparison uses the undivided equation, which applies at zero. The removable value for the divided equation, the passage from a generating function to its formal series, the bound $4/N$ and the computational complexity are manuscript deductions. The graph process and its limiting component counts, the identification of the missing mass with the giant fraction, the uniform component law and the interpretation of finite sums by walks or Dyck paths are outside the formalization. The absorption comparison is a finite sum identity. It does not construct a probability space.
