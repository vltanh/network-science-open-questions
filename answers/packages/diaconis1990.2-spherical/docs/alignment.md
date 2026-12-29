# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/TreeSpheres/Challenge.lean) · [Solution](../lean/palomar/TreeSpheres/Solution.lean) · [Dependencies](paper_routes.tsv)

The namespace is `TreeSpheres`. The comparator statements use `TreeSpheresChallenge`. In `ret p q d n i`, a positive depth means complete reflection at the leaf, and depth zero denotes the infinite recurrence. The passage transform `pass` and the survival probabilities `survive` are defined by the first-step recurrences. The clock `clock` denotes the rational expression for the transform. The variable $x$ is the nonholding spectral parameter or the transformed generating argument, as appropriate. A positive natural index is written as a successor where needed.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `leaf` | Factorization of the leaf defect for the normalized spherical recurrence. |
| Lemma 2 | `sine` | Trigonometric identity with $q=pt^2$ and $\rho=2pt$. |
| Theorem 3 | `roots` | Root test at cosine arguments with nonzero sine. |
| Lemma 4 | `first` | Shortest inward return probabilities below the boundary. |
| Theorem 5 | `agree` | Equality of the return recurrences before the boundary can affect them. |
| Lemma 6 | `front` | First difference at a positive level. |
| Theorem 7 | `sharp` | Exact first difference at the root. |
| Lemma 8 | `positiveB` | Positivity and order of the auxiliary polynomials for $x\ge1$. |
| Theorem 9 | `passage` | Quotient representation of the passage recurrence. |
| Theorem 10 | `increment` | Successive rational transforms differ by the normalized passage factor. |
| Lemma 11 | `normalization` | Evaluation of the auxiliary recurrence at one. |
| Theorem 12 | `block` | Product identity with starting level $n+1$ and block length $k$. |
| Lemma 13 | `exponential` | Survival recurrence bound under the displayed multiplier equation. |
| Lemma 14 | `geometric` | Bound for a finite geometric sum. |
| Lemma 15 | `eventGap` | Event discrepancy bound in terms of the good and bad masses. |
| Theorem 16 | `variation` | Supremum bounds for any set of event mass pairs with the stated witness. |

The spectral interpretation of the recurrences, the spectral weights and inversion, use of the Diaconis and Fill generating function, passage-time and conditioning arguments, and the construction of observable events for finite and infinite blocks are manuscript arguments. Lean checks the algebraic and recurrence claims and the abstract discrepancy inequalities. The comparison uses distributions of the times across depths. It makes no assertion of a joint stopping rule on the finite tree walks.
