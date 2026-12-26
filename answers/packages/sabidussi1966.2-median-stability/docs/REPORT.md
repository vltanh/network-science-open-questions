# The source question and the Lean statements

The [manuscript](paper.pdf) uses the distance-sum median, called the center in [Sabidussi, pp. 592–594](https://doi.org/10.1007/BF02289527). Its distance sum is the negative of the score when rankings use negated transmission. On connected graphs of order greater than one, minimizing it gives the same ranking as maximizing reciprocal closeness.

[Definitions](../lean/MedianStability/Defs.lean) use undirected loopless simple graphs. Connectivity matters because Lean’s natural-valued distance defaults to zero on unreachable pairs. The sum includes the zero self-distance. The margin uses integer subtraction so negative differences survive. A switch removes $zw$ before adding $xz$. The contraction hypothesis $d(x,w)\le d(x,z)$ expresses the verbal criterion on p. 592. The display on that page compares $d(x,w)$ to $d(w,z)$. The example satisfies both because $xw$ is an edge and $d(x,z)=2$.

## Correspondence

The [metadata](../lean/palomar/MedianStability/formalization.yaml) links the numbered results to [Solution](../lean/palomar/MedianStability/Solution.lean).

| Manuscript | Lean proof |
| --- | --- |
| Lemma 1 | [Comparison](../lean/MedianStability/Comparison.lean) follows a shortest path towards $x$ by induction on distance. The contraction applies to infinite graphs and permits a redundant operation. |
| Theorem 2 and Corollary 3 | `point_bound` separates walks consisting of old edges from walks visiting $x$. Summing gives the bound at the new distance. The certificate tests all possible positive integer distances. |
| Lemma 4 and Theorem 5 | Opposite orientations of the bound give equality for the endpoints. `unbeaten_iff` identifies a unit cap with a distance vote. `margin_full` uses both triangle inequalities. The candidate contributions cancel in `unit_le_total`, so initial minimality follows from the vote condition. The statement about all improvements implies the versions for single insertions and admissible switches together, as a failed vote supplies an insertion. |
| Theorems 6 and 7 | [Extremal](../lean/MedianStability/Extremal.lean) proves the bound on the unit margin by counting common neighbors and comparing their distance sums. Every winning rival becomes adjacent to $x$. The deleted edge leaves at least one extra unit at its old endpoint. |
| Theorems 8 and 9 | [Witnesses](../lean/MedianStability/Witnesses.lean) constructs the sharp family with $m$ a natural number, including zero, and the strict majority example. The formal conclusions in Theorem 9 are existential. The proof instantiates the exact graph in the manuscript. |
| Theorem 10 and Corollary 11 | [Comparison](../lean/MedianStability/Comparison.lean) retains an edge sufficient for a shortest path to $x$. For a fixed rival the same edge works for every voter. Summation needs finiteness. The pointwise assertion does not. |

[Blocks](../lean/MedianStability/Blocks.lean) represents a class by a distinguished vertex and a finite set of additional copies. Adjacency is equality to one in a class table. The diagonal value two applies to distinct copies. A decreasing step realizes each positive distance and the edge inequalities bound every competing walk below. Subtracting two from the weighted row sum corrects the diagonal. In the vote the analogous corrections at the candidates cancel. The Lean proofs verify the tables by kernel reduction and reason symbolically in $m$.

## Independent computations

[The distance check](../checks/distances.py) builds the graphs directly from edge lists. Breadth-first search gives sums and votes for the witness and sample values of $m$. It tests the comparison, the pointwise reduction and the eccentricity criterion on connected labeled graphs through order five. The proofs apply without this enumeration limit.

## Literature

[Kishi (1981)](https://doi.org/10.1007/3-540-10704-5_5) identifies the transmission example in Fig. 2. The [Japanese bibliographic record](https://ndlsearch.ndl.go.jp/books/R000000004-I1720539) gives the original article. Its abstract announces the counterexample. The attribution to transmission rests on Kishi. [Koschützki et al. (2005)](https://doi.org/10.1007/978-3-540-31955-9_5) discuss the loss of the median in §§5.4.1 and 5.5.1.

[Entringer, Jackson and Snyder (1976), Property 2.2](https://doi.org/10.21136/cmj.1976.101401) give the adjacent-vertex identity. [Skibski (2023)](https://doi.org/10.1016/j.socnet.2023.01.005) treats distance preference and closeness. [Boldi et al. (2024)](https://doi.org/10.1007/s13278-024-01285-y) study basin dominance and rank semi-monotonicity. [Lemma 2 of their conference paper](https://doi.org/10.1007/978-3-031-53472-0_9) gives the endpoint identity. The recipient in A5 is prescribed and a third vertex can win. Statements ensuring that some endpoint behaves well do not settle this preservation requirement.
