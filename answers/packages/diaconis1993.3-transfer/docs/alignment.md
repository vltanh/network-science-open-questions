# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/SwapEnergy/Challenge.lean) · [Solution](../lean/palomar/SwapEnergy/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The sites form a finite type. A configuration assigns a Boolean value to each site. The exchange operator acts on the arguments of a real function. The quantity `total G (energy f)` is twice the Laplacian quadratic form.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `correlation` | Gram identity for binary exchanges, including coincident sites. |
| Lemma 2 | `square` | Quadratic inequality for real signed coefficients. |
| Lemma 3 | `star` | Weighted star bound of Anshu, Gosset and Morenz. |
| Lemma 4 | `triple` | Mixed term bounded by row sums and codegrees. |
| Theorem 5 | `deficit` | Energy bound for every real unit vector. |
| Corollary 6 | `exclusion` | Eigenvalue bound under the scaled eigen-equation. |
| Theorem 7 | `matching` | Variational estimate under the finite directed move certificate. |

`Regular` permits loops and requires a common row sum. The codegree bound concerns distinct indices. `Mode` accepts any solution of the full binary equation, including vectors extended by zero from an invariant sector. `Trial` states the free-edge inequality, the extension bound and the marked-edge identity. Its sites index trial states.

The sector interpretation, factorizations of permutations, matching construction, Rayleigh principle, complete bipartite example and asymptotics are manuscript arguments outside the comparison. The executable checks test small cases of the interpretations.
