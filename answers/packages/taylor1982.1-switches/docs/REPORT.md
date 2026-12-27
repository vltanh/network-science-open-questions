# Formal statements and proof coverage

[Manuscript](paper.pdf) · [Definitions](../lean/SafeSwitches/Defs.lean) · [Challenge](../lean/palomar/SafeSwitches/Challenge.lean) · [Solution](../lean/palomar/SafeSwitches/Solution.lean) · [Metadata](../lean/palomar/SafeSwitches/formalization.yaml)

## Interpretation

[Taylor](https://doi.org/10.1137/0603011), pp. 114 and 115, fixes degrees at the labels for labelled realizations and defines completeness on isomorphism classes. Theorem 3.1 establishes labelled connectivity of the realization graph for two-connected simple graphs. Section 4 singles out arranging the neighbours of a minimum-degree label and keeping connectivity after deletion. The draft treats the labelled problem. Every switch uses independent edges and inserts absent edges.

A graph on an ambient type of labels is a relation. `Simple` requires symmetry and irreflexivity. The active vertices form a finite set `W`. Neighbourhoods and degrees are restricted to this set. With more than $k$ active labels, `Strong W k G` says every nonempty set with a nonempty opposite side has at least $k$ exterior neighbours. This is the vertex cut test. Deleting a smaller boundary would separate the two sides. Conversely a component after a separating deletion has all its exterior neighbours among the deleted vertices.

The switch `swapEdges` is a single step. The expression `shift` names an auxiliary relation used in the proof. The constructors of `Route` give a stationary walk, a legal step with both ends good, reversal and concatenation. The natural number index is the length. Each step preserves the degrees on `W` and leaves adjacency fixed outside `W`. The relation `Same` records these equalities. On the full label set the exterior requirement is empty. On a smaller label set it keeps the edges of the removed labels fixed so they can be restored when lifting the walk.

## Comparison targets

The exported declarations are in `SafeSwitchesChallenge`.

| Manuscript | Declaration | Formal claim |
| --- | --- | --- |
| Theorem 1 | `transfer` | For $k=q+1$, a legal switch realizes the prescribed transfer and its result is good. |
| Theorem 2 | `normalize` | Every permitted tie breaking for one highest-degree neighbourhood is reached in a walk of length equal to its initial deficit. |
| Theorem 3 | `peel` | Under the degree hypothesis, deletion of the designated label turns $k$-connectivity into an equivalent $(k-1)$-connectivity test. |
| Theorem 4 | `reduction` | With $k=m+2$, a residual pair on a common subset smaller by $m$ labels has equal degrees there. A two-connected walk between them gives a walk between the given graphs. |
| Corollary 5 | `threshold` | The degree condition implies the labelled transformation result given `TaylorTwo`. |

The predicate `Profile` requires that every nonempty set of $i\le s$ vertices contains a degree of at least $k+i-1$. The manuscript translates this to an inequality on the $i$th smallest degree. A member of `Hubs` has at most $s$ non-neighbours among the other labels. These tests use the full degrees at the current stage. Fixing the same neighbourhood on both sides gives equal residual degrees. When the removed label is restored, each graph on the residual walk has the same full degrees and passes the deletion test.

Theorem 4 takes no external mathematical input. Corollary 5 has an explicit hypothesis for Taylor's labelled two-connected theorem, restricted to the active labels with fixed adjacency outside. Apply Taylor to the induced graphs and retain the exterior adjacency to obtain exactly this hypothesis. The base theorem and the translation of the subset test into sorted degrees are manuscript arguments. The arbitrary-degree transformation for $k\ge3$ remains open.

## Verification

[Audit.lean](../lean/scripts/Audit.lean) traces declarations through the library and Solution. The [proof routes](paper_routes.tsv) identify citations among numbered statements. The comparator permits `propext`, `Classical.choice` and `Quot.sound`. The [replay script](../checks/replay.py) compares exports with Lean, Nanoda and verified Con-Ron. Statement placeholders occur in Challenge.

The [finite checks](../checks/switches.py) enumerate labelled simple graphs of orders two through six. They compute vertex connectivity by deletion, try each directed transfer at maximum positive connectivity, construct a top neighbourhood with ties broken by label and test the deletion equivalence. A search over legal switches checks the labelled families covered by the degree condition. The example on seven vertices tests the opposite degree order and a fixed earlier neighbourhood. The examples are independent of the formal statements.
