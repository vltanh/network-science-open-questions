# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/MarkedPath/Challenge.lean) · [Solution](../lean/palomar/MarkedPath/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library uses namespace `MarkedPath` and the comparator targets use `MarkedPathChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `admissible` | The displayed point satisfies the unit-capacity LP with budget two, has value one and assigns potential one third to the start u. |
| Lemma 2 | `minimum` | Every feasible point has value at least one. |
| Theorem 3 | `extreme` | A feasible midpoint representation of the displayed point forces its first endpoint to equal that point. |
| Lemma 4 | `source` | Every positive-cost violation starts at u and has size three. |
| Lemma 5 | `extract` | A simple path from u to the sink meeting a marked arc exists exactly when a simple core path goes through z. |
| Lemma 6 | `assemble` | A zero-cost packing always exists from u, and a core path through z gives a positive-cost violation. |
| Theorem 7 | `reduction` | Positive-cost separation over all starts is equivalent to the core path test under either cardinality convention. |

The type `Core` encodes the loopless input graph and the unique exit from z. The constructor `O` embeds its vertices, and `K` denotes the auxiliary vertex h. The arc relation `link` includes the bypass and returns to a. Real variables `a`, `b` and `g` represent $\alpha$, $\beta$ and $\gamma$. The arc variables extend by zero off the graph, making sums over ordered pairs equal the arc sums. The midpoint criterion suffices for extremality by convexity. Swapping its endpoints gives the equality for the second endpoint.

A path list omits its prescribed start. The predicate `pack` checks adjacency, endpoint, vertex simplicity including the start, and disjointness of arc sets. The function `price` sums over the union of used arcs. In `hit`, the Boolean `maximum` selects either the maximum packing size or any size above the budget. The path results allow arbitrary vertex types, including finite ones. Finite enumeration is required for the LP sums.

The ordinary separator, the reduction from directed disjoint paths to the core test, the complexity deductions and the extension to trails are manuscript arguments. The [finite checks](../checks/paths.py) include the trail variant.
