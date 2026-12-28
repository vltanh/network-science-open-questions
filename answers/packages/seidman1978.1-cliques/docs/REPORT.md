# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/PlexCliques) · [Challenge](../lean/palomar/PlexCliques/Challenge.lean) · [Solution](../lean/palomar/PlexCliques/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

[Defs](../lean/PlexCliques/Defs.lean) defines `Plex` by the minimum degree condition on a finite simple graph $G$. By `degree_iff` this bounds the maximum complement degree by $k-1$ for $k\ge1$. Mathlib's `Maximal G.IsClique` uses inclusion. The unique maximal clique of the empty graph on no vertices is the empty set.

The cut relation `Accept` requires each row to be split across the sides and its union to be a maximal clique. The boundary `X` lies on the left and contains the left end of every crossing complement edge. The `Left` test fixes the label array, while `Right` checks which completions it admits. In `Cover` a rectangle is a pair of predicates on the two sides. The lower bound concerns an exact union of rectangles at the specified cut. It applies to overlapping covers and makes no running-time assertion for unrestricted algorithms.

Rows are indexed and may repeat. In `Realized` the common intersection equals the prescribed set. A tuple with two identical rows represents that maximal clique as its own intersection. For the clique graph only distinct rows are adjacent. Theorem 9 allows representatives from all maximal cliques.

## Claims

The table uses the namespace `PlexCliques`. Comparison targets have the same name in `PlexCliquesChallenge`. The [axiom audit](../lean/scripts/Audit.lean) covers the library and Solution.

| Result | Declaration | Argument | Comparison target |
| --- | --- | --- | --- |
| Lemma 1 | `local_iff` | Maximality as independence and domination in the complement | Library |
| Theorem 2 | `rectangles` | Exact union and uniqueness of the labels | Yes |
| Theorem 3 | `weighted` | Bijection with labelled rectangles and distribution of side weights | Yes |
| Lemma 4 | `advance` | Any representatives with the same labels pass the same next tests | Library |
| Lemma 5 | `table` | Word test on the paths of order six | Library |
| Theorem 6 | `sharpCover` | Inject diagonal words into the covering rectangles | Yes |
| Theorem 7 | `colors` | Color the union outside the target and extend the color classes with the target | Yes |
| Lemma 8 | `paint_total` | Enlarge a colorable set if it misses an open neighborhood | Library |
| Theorem 9 | `threshold` | Sharp criterion at the complement degree bound | Yes |
| Corollary 10 | `three` | Empty intersection and universality in a nonempty 3-plex | Yes |
| Theorem 11 | `sharpArity` | Omitting each leaf forces a different center | Yes |

[Sum](../lean/PlexCliques/Sum.lean) works in a semiring with left factors first. For the polynomial interpretation, choose a commutative polynomial semiring and take each weight to be a product of vertex variables indexed by the rows containing the vertex. [Advance](../lean/PlexCliques/Advance.lean) handles the update for any set of rows receiving a new vertex. [Paths](../lean/PlexCliques/Paths.lean) verifies the finite compatibility table by kernel reduction and lifts it to all row and path counts.

[Colors](../lean/PlexCliques/Colors.lean) assigns a selected row to each vertex of a total dominating set. In `Palette` the coloring function is defined on the ambient graph and only its restriction to the dominating set matters. [Bounded](../lean/PlexCliques/Bounded.lean) colors a new neighbor while reserving a different color for an undominated vertex. [Sharp](../lean/PlexCliques/Sharp.lean) uses `true` for centers and `false` for leaves.

## Tests

[The program](../checks/cliques.py) compares a sweep with brute-force inclusion maximality on all labelled graphs through order five. Tests also compare the rectangles on every cut through order four with labelled clique pairs, including their multiplicities. The total domination criterion is tested by direct partial colorings through order four. The residual isolate criterion is tested against intersections through order five.

Tests include the diagrams from the manuscript, the overlap distribution for the complement of a path on six vertices, clique coronas and long paths and cycles. For these components the program compares the size distribution with the gap formulas on page 1. The examples, polynomial specializations, computational cost and executable implementation are separate from the kernel targets.

## Sources

[Seidman and Foster, pp. 143 and 145 to 147](https://doi.org/10.1080/0022250X.1978.9989883) define k-plexes and the clique graph and discuss the complement. Their result on completeness for a 3-plex with a universal vertex is the sufficient direction of Corollary 10. [Wang, Yu and Long](https://doi.org/10.1109/ICDE65448.2025.00051) give the construction for 3-plexes in [Algorithms 6 to 8 and Theorem 4](https://arxiv.org/abs/2412.08218v1).

[Dod, Sections 2 and 4](https://arxiv.org/abs/1602.08250v1) gives the component product, path coefficients and cycle recurrence. [Jahari and Alikhani](https://doi.org/10.1016/j.dam.2020.10.019) derive path coefficients in [Theorem 4.4 of the preprint](https://arxiv.org/abs/1808.07369v3). [Focke et al., Section 1 and Theorem 1.3](https://doi.org/10.1145/3731452) cover independent domination with neighbor counts zero inside and positive outside the selection. Their [hardness results](https://doi.org/10.1145/3708509) concern treewidth algorithms. Theorem 6 is an unconditional statement about rectangles for labelled tuples at a fixed cut.

[Payan](https://doi.org/10.1016/0012-365X(78)90008-0) treats covering by minimal transversals, the complementary formulation of empty common intersection. [Schaudt](https://doi.org/10.1016/j.ipl.2014.08.010) relates disjoint maximal independent sets to bipartite total domination and odd-cycle corona obstructions. [Bowler et al.](https://doi.org/10.1016/j.dam.2017.05.004) study the minimum chromatic number of a total dominating set in [Section 1 of the preprint](https://arxiv.org/abs/1702.00973v1). The residual formulation allows arbitrary targets, and the degree bound gives sharp uniform control of the number of rows.

The literature search on 27 December 2026 covered citing papers, arXiv, GitHub, Lean community discussions, Palomar, Zenodo and DataCite. No direct treatment of the full labelled counting and intersection question for general k-plexes was located. The literature comparison is separate from the formal claims.
