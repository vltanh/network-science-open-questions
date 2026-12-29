# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/PathCover/Challenge.lean) · [Solution](../lean/palomar/PathCover/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In namespace `PathCover`, the relation `G` can be asymmetric up to Theorem 5. An ordered gap has disjoint, nonempty shores and no forward edge. Diagonal entries have no effect. For symmetric input on $n$ vertices, the condition on every gap is the separator criterion for vertex connectivity. A gap with shores of combined size $s$ exhibits a separating deletion of size $n-s$. Conversely any deletion leaving a disconnected graph gives such a gap by splitting the surviving components into nonempty classes. The theorem requires $n\ge\kappa+2$ and permits $\kappa=0$.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `projections` | The row and column projections of pairwise disjoint tight rectangles each have cardinality at least the family size. |
| Lemma 2 | `matching` | A cross-free family admits a permutation using the allowed steps. Inactive rectangle nodes are fixed. |
| Lemma 3 | `splice` | Suppressing the rectangle nodes gives a permutation hitting every active rectangle. |
| Lemma 4 | `switching` | For a closed family, a permutation covering the pairs compatible with a pivot implies one covering the family. |
| Theorem 5 | `permutation` | A single permutation hits all tight ordered pairs. |
| Lemma 6 | `prune` | A fresh covering graph of maximum degree at most two contains a linear subcover with a strict walk length bound. |
| Theorem 7 | `paths` | A fresh symmetric linear forest raises vertex connectivity by one and bounds path order by the initial order minus the initial connectivity parameter. |

`Linear` bounds degrees by two and requires a vertex of induced degree at most one in every nonempty vertex subset. The latter excludes exactly cycles in a finite simple graph. `Fresh` excludes loops and all existing edges. `Short H m` tests every walk of positive length $r+1$ with no immediate reversals, represented by the initial segment of a sequence, and gives $r+1<m$. This yields the bound on vertices since a path on $s$ vertices has $s-1$ edges.

The equivalence with connectivity by vertex deletion and the example showing sharpness are manuscript arguments. The combinatorial check implements the construction separately. Neither the theorem nor the check asserts minimum cost.
