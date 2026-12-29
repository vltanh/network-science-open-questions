# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/TieVolume/Challenge.lean) · [Solution](../lean/palomar/TieVolume/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In `TieVolume`, `Coord k` is the real coordinate space indexed by `Fin k`, with ordinary product Lebesgue measure. `Space k l` is the product for ordered coordinates, spatial coordinates and free offsets. The affine map in `chart` applies the block diagonal map with blocks $A,B,I$ and then $U$, followed by translation by $v$. The domain is the product of `chamber k`, a set $P$ and a box of free coordinates. The chamber uses strict coordinate ordering with endpoints allowed. The product includes the zero-dimensional case.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `orderedVolume` | Disjoint permuted chambers give the factorial volume bound. |
| Lemma 2 | `chartVolume` | The image bound uses the absolute determinants of the two linear blocks. |
| Theorem 3 | `comparison` | A finite family covering the product up to a null set gives the stated quantitative inequality. |
| Lemma 4 | `distinctHoles` | The first coordinate cannot exclude different colors at the same value under the prefix condition. |
| Theorem 5 | `alignedBound` | Holes starting within one interval of length one force the sharp gap bound. |
| Theorem 6 | `grids` | Closed grids cover with compact pieces of diameter at most one and same-color distance at least the reciprocal of the dimension. |

The real volume `volume.real` is finite on the bounded sets in the paper. Theorem 3 requires compact $P_i$ and almost everywhere coverage of the target. The proof bounds the measure of the union by that of compact supersets before passing to real volumes. The determinant bounds, the sum of the domain volumes and the almost everywhere covering property are explicit hypotheses. In the manuscript $\ell=b-k$, $W$ is the volume of the large box, $N$ is the number of possible subsets of $k+1$ indices out of $n$, and $D$ is the product bound on the primal and dual determinants.

Sections 3 and 4 give the polyhedral approximation, the application of Brouwer's theorem, removal of exceptional offsets, the determinant estimates, passage to the limit and Euclidean section argument in ordinary mathematics. The formal comparison does not assert these hypotheses for arbitrary covers.

In the exclusion results $d$ in the Lean signatures is the dimension minus one. The coordinate numbered one in the manuscript has index zero in Lean. The predicate `prefixGap` quantifies over all prescriptions of earlier coordinates. The predicate `hole` excludes every point with the given coordinate in an open interval. The deduction of aligned starting points from separated projections is in the manuscript. For the construction `grids`, the Lean parameter $d$ is the actual dimension. The inequalities for `tile` are multiplied by $d$, and `dist` on this space is the supremum distance.
