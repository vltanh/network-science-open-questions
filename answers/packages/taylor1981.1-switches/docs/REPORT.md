# Scope and proof correspondence

[Manuscript](paper.pdf) · [Library](../lean/ExactSwitch) · [Challenge](../lean/palomar/ExactSwitch/Challenge.lean) · [Solution](../lean/palomar/ExactSwitch/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Model

In [Defs](../lean/ExactSwitch/Defs.lean) a graph is a symmetric natural matrix with edge multiplicities off the diagonal. The diagonal records twice the loop multiplicity. Row sums give the degrees. The flag in `Valid` forbids loops when false and permits even diagonal entries when true. A switch deletes available edge copies and inserts a new pairing of the same ends. An exchange with the same output has no effect on reachability.

A pair of shores consists of disjoint nonempty vertex sets with no crossing edge. The complement of their union is a disconnecting deletion. Every deletion leaving disconnected support yields such a partition of the remaining vertices. Thus `Exact` specifies the minimum deletion size for noncomplete support. It excludes complete support. All claims about exact $k$ have order at least $k+2$, where complete graphs are outside that class.

The relation `Walk` is finite reachability by switches between valid realizations at exact connectivity. [Move](../lean/ExactSwitch/Move.lean) proves reversibility and degree preservation. [Labels](../lean/ExactSwitch/Labels.lean) transports cuts and switches across permutations. Its `lift_path` and `Obstruction.unlabelled` allow changes of representative between steps. Thus the separation of all labellings of a target also separates the isomorphism classes. The degree lists in the manuscript use vertex order. A common permutation can sort them.

## Claims

The table uses the namespace `ExactSwitch`. Comparison targets have the same name in `ExactSwitchChallenge`. The [axiom audit](../lean/scripts/Audit.lean) covers the library and the Solution.

| Result | Declaration | Argument | Comparison target |
| --- | --- | --- | --- |
| Lemma 1 | `smallMultigraph` | Degree equations on three vertices | Yes |
| Theorem 2 | `multigraph` | Independent edges force a spanning cycle after a switch | Yes |
| Lemma 3 | `tightOrder` | Maximum shore total two is equivalent to a nonempty matching of missing pairs | Yes |
| Theorem 4 | `pseudograph` | Exhaust the endpoint choices for a path with double edges and loops | Yes |
| Lemma 5 | `normalize` | Reduce doubled pairs until the graph is simple or has form $F$ | Library |
| Lemma 6 | `simple_connected` | Correct missing pairs one switch at a time | Library |
| Lemma 7 | `frame_connected` | Transpose or replace marked vertices of $F$ | Library |
| Theorem 8 | `tightConnected` | Join reductions of equal degree lists through endpoints of the same kind | Yes |

[Obstructions](../lean/ExactSwitch/Obstructions.lean) uses finite case checks for local choices of edges, with symbolic multiplicities. The multigraph proof transfers an endpoint check on multiplicities $1,1,2$ to the full range. In the pseudograph proof a switch that changes the graph either isolates a vertex or leaves every pair of distinct vertices present. The argument allows every pairing of ends, including switches with shared vertices.

[Rows](../lean/ExactSwitch/Rows.lean) accounts for the degree bound at each vertex. [Pivot](../lean/ExactSwitch/Pivot.lean) exchanges present pairs for missing pairs. In the reduction and the matching alignment, counting ordered pairs doubles each decreasing quantity in the manuscript. The notation $F$ corresponds to `frame`. The final conclusion `Walk false k G H` uses loopless multigraphs and independent switches even for inputs supplied as pseudographs. The row bound rules out loops and `Walk.allow_loops` includes the resulting path in the pseudograph class.

## Tests and evidence

[The executable checks](../checks/switches.py) represent individual edge copies and compute connectivity by vertex deletion and search. They test the examples and their boundary cases. At $t=1$ the displayed multigraphs are one switch apart. At $p=1$ the displayed pseudographs are isomorphic. For $2\le n\le7$ the program generates all labelled realizations of the sorted degree profiles allowed by Theorem 8, allowing loops in generation. It checks absence of loops in the qualifying graphs and searches their independent switches. The formal proofs are independent of this enumeration.

[Taylor, Sections 1, 3 and 4](https://doi.org/10.1007/BFb0091828) distinguishes ordinary connectivity from the exact condition. Section 5 treats infinite sequences and finite differences. The [1982 simple graph theorem](https://doi.org/10.1137/0603011) preserves at least 2-connectivity. [Bousquet and Mary](https://doi.org/10.1007/978-3-030-04693-4_18) study connected induced subgraphs on a nested family in loopless multigraphs. [Theorems 2 and 3 of the preprint](https://arxiv.org/abs/1809.05443v1) cover that family and ordinary connectedness. These results allow the cut size to increase.

The literature search on 27 December 2026 covered citing papers, arXiv, GitHub, Lean community discussions, Palomar, Zenodo and DataCite. No general answer to the fixed higher connectivity questions was located. The search and source comparisons are separate from the formal claims.

The next case at order $k+2$ is maximum degree $k+2$. The surplus degree above the support degree can then reach two. Surplus edges can meet, so a reduction must handle paths, cycles and loops while preserving a missing pair.
