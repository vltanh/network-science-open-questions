# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Pendant/Challenge.lean) · [Solution](../lean/palomar/Pendant/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Pendant`. The free-center inequality `Controls` uses unnormalized costs. On the exceptional-vertex graph, `V` is the clique, `H` is the neighborhood of the extra site and `k` is one less than the particle count. The entries of `SliceData` are the values with that site empty and occupied, respectively. Only values on the indicated layers contribute.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `transfer` | Transfer of an unweighted comparison under pointwise mass inequalities. |
| Lemma 2 | `cliqueIdentity` | Complete graph energy about the uniform mean. |
| Theorem 3 | `fastWalk` | Single-walk Poincaré bound at arbitrary attachment sets. |
| Lemma 4 | `layers` | Incidence counts across consecutive layers. |
| Lemma 5 | `massBound` | Cost of the extra-site indicator about any center. |
| Lemma 6 | `cutValue` | Energy of that indicator by counting successful moves. |
| Theorem 7 | `slowExclusion` | Upper bound for every admissible exclusion constant. |
| Theorem 8 | `obstruction` | Finite constraint on the comparison factor for the clique family. |
| Theorem 9 | `noUniversal` | Simultaneous failure above one particle for every sufficiently large clique with a leaf. |
| Lemma 10 | `fiber` | Pairing estimate for Euclidean lengths. |
| Lemma 11 | `recenter` | Recentring a weighted quadratic cost at the uniform mean. |
| Theorem 12 | `moment` | Weighted second moment under the norm and energy bounds for the occupation fibers. |

The manuscript identifies the displayed costs with the Markov chain, invokes the finite spectral characterization and applies the published equality of unit-rate gaps. It supplies the application of the fiber pairing across all graph edges, the assembly of (1) and the asymptotic conclusions. The counterexample in Theorem 9 is independent of the published equality. The [exact checks](../checks/degree.py) construct the weighted Laplacians from proposals.
