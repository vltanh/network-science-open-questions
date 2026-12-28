# Scope and proof correspondence

[Manuscript](paper.pdf) · [Lean library](../lean/ForcedGraph) · [Challenge](../lean/palomar/ForcedGraph/Challenge.lean) · [Solution](../lean/palomar/ForcedGraph/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Interpretation

The [rank statements](../lean/ForcedGraph/Rows.lean) index the degree list from zero. The rank tests use a high segment of length $h$ and low entries in the half-open interval $[h,n)$. The formal reduction assumes the degree bounds in these segments. It concerns the inequalities only. Parity and the equivalence of the inequalities with graphicality use the classical criterion in the manuscript.

The [packing statements](../lean/ForcedGraph/Packing.lean) count addresses by threshold position. The choice cost uses the least exponent $b$ with $c+1\le 2^b$. The packing estimate uses the consequence of a greedy cut that neighboring weights have sum greater than the budget.

The [search theorem](../lean/ForcedGraph/Search.lean) gives an equivalence at any fixed disjoint split of the active vertices. A state determines the addresses it requests. The restrictions exclude all requests to the opposite side and check both directions against the separator. Ancestor restrictions are included in the incoming unary predicate.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library declarations and the Solution. Comparator names use the ForcedGraphChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `ranks` | Reduce the full list of inequalities to the high ranks. |
| Lemma 2 | `ends` | Check the last high rank of each constant run. |
| Lemma 3 | `improve` | Preserve rank inequalities when high entries fall and low entries rise. |
| Lemma 4 | `capacity` | Read a truncated sum from the count and sum below a cutoff. |
| Lemma 5 | `ordered` | Order prefix addresses by the rank tested. |
| Lemma 6 | `bits` | Bound a multiplicity's choice weight by the multiplicity. |
| Lemma 7 | `choices` | Bound joint choices within the bit budget. |
| Lemma 8 | `packing` | Control the number of blocks by the total weight. |
| Theorem 9 | `separate` | Combine two restricted assignments along an assigned separator. |
| Lemma 10 | `budget` | Sum square roots along a balanced descent. |

## Verification boundary

The use of Erdős–Gallai and Havel–Hakimi, the intermediate-degree exchange and its parity argument, the construction of the paths, planar embedding, existence and enumeration of separators and the complexity analysis are manuscript arguments. The algorithm is subexponential for explicit lists. A polynomial bound and a coNP-hardness proof both remain open.

The [executable check](../checks/forced.py) tests the search against all pairs of positive graphical lists with combined length at most eight, using Havel–Hakimi as the independent test for each list. It includes a common-cutoff example, Wang's examples, zero entries, the order-sixteen obstruction to bounding one maximum by the full rank and prescribed-rank cases requiring comparisons between blocks.
