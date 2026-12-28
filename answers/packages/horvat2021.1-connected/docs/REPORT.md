# Scope and proof correspondence

[Manuscript](paper.pdf) · [Lean library](../lean/ConnectedMoves) · [Challenge](../lean/palomar/ConnectedMoves/Challenge.lean) · [Solution](../lean/palomar/ConnectedMoves/Solution.lean) · [Proof dependencies](paper_routes.tsv)

## Interpretation

The [split argument](../lean/ConnectedMoves/Split.lean) uses the symmetric adjacency relation and the row in the common-neighbor clique. The inclusion and comparability hypotheses arise when the short flip detours fail. For rigidity use integer adjacency matrices and weights $1,-1,0$ on the clique, the independent set and the remainder. Saturation gives the pointwise sign condition.

In [Sparse](../lean/ConnectedMoves/Sparse.lean) the balance is $2-D_x$ for a contracted degree $D_x$. For the support estimate, $U$ consists of labels of alternating trails and $R$ comprises their boundary positions. The five candidates for an interior position are its own red partner and four possible shortcuts. The relation can fail at the label itself and at a potential duplicate of a blue edge.

The [record argument](../lean/ConnectedMoves/Records.lean) applies both to cyclic components and to ordered cycles in the parent array. The [path argument](../lean/ConnectedMoves/Path.lean) permutes distinct vertices along an induced path with permissions at both anchors. The [comparison](../lean/ConnectedMoves/Count.lean) uses lists of ordered matrix entries. Each undirected edit uses two addresses. The transfer takes the section, telescoping relations and load estimate as hypotheses.

## Correspondence

The [audit](../lean/scripts/Audit.lean) checks the library declarations and the Solution. The comparator uses the ConnectedMovesChallenge namespace.

| Paper | Declaration | Scope |
| --- | --- | --- |
| Lemma 1 | `forced` | Rigidity of entries with nonzero additive weights. |
| Lemma 2 | `reversePath` | Reverse a word with restrictions on its first and last positions. |
| Lemma 3 | `split` | Extract a split factor under neighborhood inclusion and comparability. |
| Lemma 4 | `allocate` | Allocate vertices of prescribed balance between two trees. |
| Lemma 5 | `cancel` | Cancel side indicators outside a possible exceptional component. |
| Lemma 6 | `recover` | Recover leading letters of ordered segments by records. |
| Lemma 7 | `splice` | Bound lost consecutive links through a common subsequence. |
| Lemma 8 | `support` | Count labels from degree bounds and exceptional shortcuts. |
| Lemma 9 | `codes` | Encode a matrix by the edited addresses, entries and a tag. |
| Lemma 10 | `route` | Estimate squared cost from route length and load. |
| Theorem 11 | `transfer` | Transfer a counting Poincaré inequality along a surjection with a section. |

## Verification boundary

The construction of flip detours, the graph interpretation of the forced split, interpolation with a fixed exterior, construction and decoding of both projections, legality and loads of graph routes, spectral inputs and mixing bounds are manuscript arguments. Polynomial dependence on the order for arbitrary degree sequences with both parameters growing remains open.

The [finite checks](../checks/connected.py) compare the recursive partition to actual flip classes of all connected labelled graphs through order six. They test interpolation for every partition and positive free degree sequence through order five. For sorted positive degree sequences at order five with cycle rank at most two they enumerate the words, decode cycle segments, test the support and verify availability of a connected simple repair and coverage of the targets. Separate examples test a split without universal vertices and the multigraph edge-copy rule.
