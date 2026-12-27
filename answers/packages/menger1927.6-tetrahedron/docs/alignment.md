# Formal statements and scope

[Manuscript](paper.pdf) · [Definitions](../lean/Tetrix/Defs.lean) · [Challenge](../lean/palomar/Tetrix/Challenge.lean) · [Solution](../lean/palomar/Tetrix/Solution.lean)

## Interpretation

[Menger, pp. 107–108](https://doi.org/10.4064/fm-10-1-96-115) specifies the four corner tetrahedra that remain after removing the interior of the octahedron. Taking that interior relative to the solid at each step gives exactly the retained children. The [three-dimensional formalization](https://github.com/formal-network-science/lean4-menger1927/blob/6011f16f8a4aa09a5501200a9a881ec68731ddd4/Menger1927/PartII/Tetrahedron.lean#L78) treats this interpretation and proves the order bound and decomposition property stated in the source.

Here `Point` is the product of four real lines with the maximum metric. The original solid is the simplex cut out by coordinate sum one and nonnegativity. Its identification with the solid in three-space uses the four barycentric coordinates. `stage` takes a union over addresses at a fixed depth. `tetrahedron` intersects the stages. `Embeds X` means that a map into the product is a topological embedding and takes every point into that intersection.

In `Tests X` the scale function is chosen before the sample and the largest scale. The coloring may depend on both. Its domain is all of $X$ and its values are infinite words. Only pairs in the finite sample are tested, and `finitePrefix` shows that only the prefix of length $\max(k,\rho(k))$ matters at scale $k$. Finite assignments and truncated words can be padded arbitrarily. `Fits` uses a strict distance threshold in the forward implication and a weak bound in the reverse implication. `Near` compares offsets coordinate by coordinate.

## Correspondence

Each name is in `Tetrix` with a comparison statement in `TetrixChallenge`. The [proof dependencies](paper_routes.tsv) use the manuscript labels.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Proposition 1 | `construction` | Start with the solid simplex and take the union of its four corner images at every step. |
| Lemma 2 | `locate` | A level $k$ cell has diameter at most $2^{-k}$. |
| Lemma 3 | `coding` | Each address represents a unique point. |
| Lemma 4 | `coherent` | A point belongs to the intersection of stages exactly when some address represents it. |
| Lemma 5 | `compare` | A distance bound implies nearness, which in turn bounds distance up to a factor of three. |
| Lemma 6 | `finitePrefix` | The test at a given scale uses only the two specified prefix lengths. |
| Lemma 7 | `compactColoring` | Passing every finite test with common scale bounds gives a global coloring. |
| Theorem 8 | `criterion` | For a compact metric space, passing the tests is equivalent to admitting an embedding. |
| Lemma 9 | `overlap` | Distinct cells of the same level meet only at ports. |
| Theorem 10 | `grid` | Crossing disjoint families of subcontinua have width at most ten. |
| Lemma 11 | `assemble` | Pointwise approximation, separation and uniform step bounds give uniform convergence to an embedding. |

## Limits

The general criterion has no connectedness or dimension hypothesis. It quantifies over a function on all natural numbers. It therefore has a different logical form from the finite graph algorithm. In `grid` both indexed families consist of nonempty compact connected subsets of the target, disjoint within each family and intersecting across families. The index type can be empty. In `assemble` the source is compact metric, the approximating maps into the target are continuous and the source approximations need only converge pointwise to the identity. The separation and increment inequalities are hypotheses.

The affine identification with the original solid and the applications to the split grid, finite graphs, complete graphs and local dendrites are outside the Lean proofs. In particular the local dendrite argument constructs the approximations needed for Lemma 11 using [Hrushovski, Loeser and Poonen, Section 7](https://doi.org/10.4171/LEM/60-3/4-4). Neither the criterion nor the graph test prescribes an ambient knot type.
