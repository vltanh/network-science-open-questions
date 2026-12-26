# Statement correspondence

The [manuscript](paper.pdf) uses order $n$. In the [challenge](../lean/palomar/SphereContributions/Challenge.lean) and [solution](../lean/palomar/SphereContributions/Solution.lean), the Lean index `n` counts free vertices and the order is `n+1`. Write $l$ for this order here. The theorem names below belong to `SphereContributionsChallenge`. The proofs are in `SphereContributions`.

## Pinned volume and signs

The [definitions](../lean/SphereContributions/Defs.lean) label vertices by `Fin (n+1)`, store pairs with smaller label first and pin vertex zero. The space of free coordinates carries product Lebesgue measure. Each bond imposes a strict Euclidean distance cutoff written as a sum of squared differences. The total `virial n m a` uses the prefactor $-(l-1)/l!$ and sign $(-1)^m$ inside the sum. The quantity `contribution n m` is $A(l,m)$ in equation (1.2).

| Comparator target | Correspondence |
| --- | --- |
| [`stars_eq`](../lean/SphereContributions/Survival.lean) | For $l\ge3$, the cut condition is equivalent to connectivity of each induced simple graph after deleting at most one vertex. The proof uses reachability in Mathlib. |
| [`cuts_exact` and `count_available`](../lean/SphereContributions/Cuts.lean) | Section 10. Inclusion-exclusion over missed cuts counts admissible edge sets. At a fixed configuration this equals the sum of the feasibility indicators over stars. |
| [`support_cut`](../lean/SphereContributions/Support.lean) | At cutoff $r>0$, every coordinate of a pinned realization has absolute value at most $(l-1)r$. The proof grows the reachable sets by crossing cuts. |
| [`scale_integral`](../lean/SphereContributions/Geometry.lean) | Scaling by $r>0$ multiplies the volume by $r^{3(l-1)}$. |
| [`virial_eq`](../lean/SphereContributions/Virial.lean) | Equation (1.2) at any diameter $a>0$. The signed sum is $(-1)^{m+1} (4\pi a^3/3)^{l-1} A(l,m)$. |

## An unconditional relative equivalent

For $h>0$, `meshSum n m h` is the finite sum $L(l,m,h)$ of Section 10. The integer grid runs from $-\lceil(l-1)/h\rceil$ to $\lceil(l-1)/h\rceil$ on each free coordinate. The proof sums the counts at the lower corners of disjoint half-open cells. All weights other than the common volume and combinatorial factor are integer counts.

| Comparator target | Correspondence |
| --- | --- |
| [`diagram_mesh` and `uniform_mesh`](../lean/SphereContributions/Mesh.lean) | Equation (10.1) for one graph and for the whole sum. At $0<2h<1$ the proof uses displacement error $2h$ in place of $\sqrt3 h$. |
| [`mesh_error`](../lean/SphereContributions/Bounds.lean) | At $h=1/(12l^2)$, the difference in absolute value between $L$ and $A$ is at most $A/l$. |
| [`stars_nonempty`](../lean/SphereContributions/Cycles.lean) | A spanning cycle meets every cut and can be extended to each $l\le m\le\binom l2$ at $l\ge3$. |
| [`contribution_pos` and `relative_limit`](../lean/SphereContributions/Limit.lean) | A cube of positive Lebesgue volume lies in every pinned region. Feasible sums are positive. The ratio $L/A$ tends to one for every feasible sequence of edge counts. |
| [`virial_limit`](../lean/SphereContributions/Virial.lean) | The ratio of the signed, scaled mesh equivalent to $B(l,m)$ tends to one for every such sequence, even with an arbitrary positive diameter at each order. |

The finite equivalent has rapidly increasing dimension. It gives relative precision through the full range of edge counts. The analytic results in Theorems 1 through 3 describe the dependence on order and density and have manuscript proofs.

## Integrability and chain constants

The [kernel definitions](../lean/SphereContributions/KernelDefs.lean) use an edge label type `I` and a vertex type `X`. The function `b` records two distinct endpoints for each edge. Different labels may lead to the same pair. `goodKernel` bounds degrees by three and multiplicities by two. A forest has strictly more incident vertices than edges on each nonempty subset of its edges. For a connected graph the maximal forests are spanning trees. The polynomial `symanzik` takes complements of maximal forests and also applies to disconnected graphs.

| Comparator target | Correspondence |
| --- | --- |
| [`forest_cover`](../lean/SphereContributions/Partition.lean) | Lemma 5. The proof [splices](../lean/SphereContributions/Splice.lean) two incidences at a cubic vertex, then [expands](../lean/SphereContributions/Forest.lean) the added edge and attaches the last incidence to the other forest. |
| [`cotrees` and `symanzik_bound`](../lean/SphereContributions/Cotrees.lean) | Equation (3.3). Extending each forest gives disjoint complements and $\prod_i\min(1,t_i)\le\Psi(t)^2$ at positive lengths. |
| [`density_integrable`](../lean/SphereContributions/Convergence.lean) | Absolute convergence of the massive integral in (3.2) by comparison with a product of one-dimensional gamma integrands. The radial identity with the simplex integral is a manuscript change of variables. |
| [`theta_evaluation` and `theta_coefficient`](../lean/SphereContributions/Theta.lean) | For the exceptional triple edge, the iterated projective integral in Section 9 equals $2\pi$. Inserting the diffusion coefficient and the symmetry order $2\cdot3!$ gives $125/27$. The simplex substitution and graph symmetry identification are in the manuscript. |
| [`correction_limit`](../lean/SphereContributions/Correction.lean) | Equation (2.7). The [hypothesis](../lean/SphereContributions/SeriesDefs.lean) is $0\le c-s^{3/2}p(s)\le K/s$ for all $s\ge3$, with $c>0$ and $K\ge0$. The target proves convergence to a negative constant and a one-sided tail bound at $M=m+2$. The use of $p(s)=Vp_s(0)$ and proof of the hypothesis are in Section 2. |

## Geometric colors

In Lemma 14 give a test point a random color, independently across points. The [finite palette](../lean/SphereContributions/ColourDefs.lean) has masses $(1-q)q^i$ for $0\le i<k$ and divides $q^k$ evenly over $m$ further colors. Here $m$ denotes the number of tail colors. Take $0\le q\le1$ and $m(1-q)\ge1$.

| Comparator target | Correspondence |
| --- | --- |
| [`palette_sum` and `palette_avoid`](../lean/SphereContributions/Palette.lean) | Total mass one for $m>0$. Forbidding any $r\le k$ colors leaves mass at least $q^r$ under the displayed conditions. |
| [`geometric_colour`](../lean/SphereContributions/Colouring.lean) | With $k$ the number of vertices, put each conflicting neighbor in the list of the later endpoint. Independent colors are proper with probability at least $q^K$, where $K$ is the number of conflicts. The geometric law has $q=e^{-p}$. |

The projection estimates, weighted kernel law, uniform lattice comparison, density variational arguments, diameter bounds and numerical intervals are outside the comparator.

## Independent checks

[Kernel checks](../checks/kernels.py) generate multigraphs of excess one through three and compare admissible subdivisions with the counts from labelled graphs through order six. Exact rational checks compare tree sums with Laplacian determinants and test the marked edge identities and bounds (5.7), (5.8) and (6.4) at the level of multiplicities and polynomial evaluations.

[Constant checks](../checks/constants.py) enclose $a_2$ and $D$ by rational interval calculations described in Section 9. Independent floating-point checks use the alternative representation credited to Rajantie in [Broadhurst, equation (33)](https://arxiv.org/abs/hep-th/9805025) and direct quadrature of the doubled cycle. These quadratures are numerical tests only.

[Mesh checks](../checks/mesh.py) compare the cut sieve with direct vertex deletion on every set of available edges through order five. They sum the probabilities of proper colorings directly and test the spatial count against the exact triangle volume.

The [archive](../submission.zip) is checked by comparing its contents to the Lean sources and rebuilding against the pinned dependencies after extraction. The [audit](../lean/scripts/Audit.lean) checks the solution and its library for dependencies beyond propositional extensionality, quotient soundness and classical choice. The [replay](../checks/replay.py) compares fresh challenge and solution exports with Lean, Nanoda and verified Con-Ron.
