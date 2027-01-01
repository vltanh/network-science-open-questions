# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Pendant/Challenge.lean) · [Solution](../lean/palomar/Pendant/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Pendant`. The free-center inequality `Controls` uses unnormalized costs. On the exceptional-vertex graph, `V` is the clique, `H` is the neighborhood of the extra site and `k` is one less than the particle count. The entries of `SliceData` are the values with that site empty and occupied, respectively. Only values on the indicated layers contribute.

The main theorem is the spectral conclusion `spectralFailure`. Theorem A is `meanComparison` applied to the optimal constants. Theorem B is `sharpAll`, using the characterization `spectralFactor`. Here `validFactor` transfers all positive admissible walk constants, and `bestFactor` is the supremum of the valid factors. All comparisons use the algebraic second eigenvalue.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `cliqueIdentity` | Complete graph energy about the uniform mean. |
| Theorem 2 | `fastWalk` | Single-walk Poincaré bound at arbitrary attachment sets. |
| Lemma 3 | `layers` | Incidence counts across consecutive layers. |
| Lemma 4 | `massBound` | Cost of the extra-site indicator about any center. |
| Lemma 5 | `cutValue` | Energy of that indicator by counting successful moves. |
| Theorem 6 | `slowExclusion` | Upper bound for every admissible exclusion constant. |
| Theorem 7 | `obstruction` | Finite constraint on the comparison factor for the clique family. |
| Theorem 8 | `noUniversal` | Simultaneous failure above one particle for every sufficiently large clique with a leaf. |
| Lemma 9 | `attachmentControls` | The attachment graph is connected and its costs and energies are those of the explicit clique and its two occupation layers. |
| Corollary 10 | `graphFailure` | Failure of the comparison on the graph with one pendant edge simultaneously above one particle. |
| Theorem 11 | `transfer` | Transfer of an unweighted comparison under pointwise mass inequalities. |
| Lemma 12 | `fiber` | Pairing estimate for Euclidean lengths. |
| Lemma 13 | `recenter` | Recentring a weighted quadratic cost at the uniform mean. |
| Theorem 14 | `moment` | Weighted second moment under the norm and energy bounds for the occupation fibers. |
| Lemma 15 | `occupation` | The norm on each occupation fiber transfers energy to the vertex set and gives exact quadratic sums. |
| Lemma 16 | `refinedMoment` | A shift of center accounting for the upper degree bound and the spread of the degrees. |
| Theorem 17 | `meanComparison` | The maximum occupied average and the ratio of arithmetic to harmonic mean give lower bounds for the gap ratio. |
| Theorem 18 | `refinedComparison` | Centering the occupation norms with the maximum degree improves the arithmetic and harmonic mean bound. |
| Corollary 19 | `regularComparison` | Equality on regular graphs, both for the optimal constants and their admissible sets. |
| Lemma 20 | `blocked` | A componentwise extension of each one-site test controls its total energy by a multiple of the exclusion energy. |
| Lemma 21 | `projection` | Projection onto additive tests gives orthogonal squared norms and additive energies. |
| Lemma 22 | `projectionBound` | Bounding the residual controls the variation of the site means on a high-degree set. |
| Lemma 23 | `scalar` | A bound on the number of high-degree occupations, weighted by squared test values. |
| Lemma 24 | `concentration` | On configurations supported entirely on high-degree sites, the variance is small. |
| Lemma 25 | `highMass` | Occupation norms bound the contribution from edges leaving the high-degree set. |
| Theorem 26 | `finiteComparison` | The high-degree set gives a finite estimate involving its size and the degree threshold. |
| Corollary 27 | `quantitative` | Minimum degree, order and particle count give an explicit estimate using a square root. |
| Corollary 28 | `uniformComparison` | A small ratio of minimum degree to order gives a uniform relative error bound for all particle counts. |
| Theorem 29 | `sharp` | The sharp factor when the prescribed minimum degree is of smaller order than the graph, with the particle count unrestricted. |
| Lemma 30 | `oneBody` | A lower bound for the shifted walk form with an exceptional direction. |
| Lemma 31 | `tensor` | Contraction by a unit vector on the product-centered layer has squared norm at most r minus one. |
| Lemma 32 | `slices` | Sum the walk inequalities after extending a function on the unoccupied sites. The error uses the squared norm on the occupied sites. |
| Lemma 33 | `averaged` | Averaging over the boundary of each occupied component bounds the energy and the added squared norm. |
| Theorem 34 | `denseComparison` | The minimum degree bound gives a comparison with relative error controlled by ρ when 64 r⁴ ≤ s ρ². |
| Lemma 35 | `weightedCut` | Upper bound on the exclusion gap retaining the occupied degree of the extra site. |
| Theorem 36 | `sharpBounds` | Finite bounds on the optimal comparison factor, simultaneously in degree and particle count. |
| Theorem 37 | `sharpAll` | For every sequence of orders tending to infinity the optimal factor divided by the claimed sharp equivalent tends to one. |
| Lemma 38 | `octopus` | The star inequality compares exclusion energies before and after eliminating the central vertex. |
| Lemma 39 | `additiveLift` | An additive lift of a centered vertex test scales the quadratic norm and the energy by the same factor. |
| Lemma 40 | `reduction` | Eliminating a vertex preserves the walk inequality and decreases the combined energies on the restricted layers. |
| Theorem 41 | `weightedComparison` | The unit-rate equivalence for arbitrary nonnegative symmetric rates, without a connectivity hypothesis. |
| Theorem 42 | `chains` | The proposal operators are reversible. The largest eigenvalue on the stationary orthogonal complement determines the optimal free-center constant for each chain. |
| Corollary 43 | `spectralFailure` | On every sufficiently large clique with a leaf the spectral comparison fails for all nontrivial particle counts above one. |
| Corollary 44 | `spectralFactor` | The spectral comparison and the transfer of admissible constants define the same factors. |

The proofs of the counting identity and the star inequality specialize to indistinguishable particles. They do not treat the labelled interchange process. The finite maximum-degree comparison proposed in the discussion and the uniformly chosen particle model are open questions in the manuscript.

The [independent tests](../checks/degree.py) form the Laplacians from proposals. The [dependency table](paper_routes.tsv) records references inside proofs. The numbered results correspond to the public statements in the comparator. The order of declarations follows their dependencies.
