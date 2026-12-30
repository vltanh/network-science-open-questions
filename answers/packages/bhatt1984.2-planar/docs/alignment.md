# Manuscript and Lean

[The dissection model](../lean/Quilt/Defs.lean) represents the mass by its nonnegative square root $g$. A cell carries that root, the inherited load $p$, reserve $E$ and coefficient $d$. A fork has parent $a$, children $b,c$, heavy mass $v^2$, separator count bound $k$, reserve release $z$ and a coefficient saving $t$. The split conditions in Section 3 are the fields of `Fork`. In particular the child load bound for each side separately is required only when $p\ge g$.

| Manuscript | Declaration in `Quilt` | Scope |
| --- | --- | --- |
| Lemma 1 | `signBalance` | Greedy choice of signs with square discrepancy bounded by the sum of squared norms. |
| Lemma 2 | `splitWeights` | Simultaneous balance in two nonnegative normalized weights. |
| Lemma 3 | `portBound` | Sum of child charges under the small and large inherited load rules. |
| Lemma 4 | `areaBound` | Joint slack and individual contraction of the child area potentials. |
| Lemma 5 | `stripBound` | Required strip width times the auxiliary size is bounded by the debit. |
| Lemma 6 | `allocation` | Existence of a proportional trim and admissible child shares with sufficient area. |
| Theorem 7 | `dissect` | Recursive real rectangle dissection for every finite plan obeying the split conditions. |
| Lemma 8 | `weightedLevels` | Geometric weighting bound for the levels. |
| Theorem 9 | `tailLower` | Lower cost forced by the level inequalities and the weighted spread estimate. |

`charge`, `area`, `debit` and `width` are $Y,X,D$ and $v+k+p$ in the text. A `Plan` is indexed by its root cell. The predicate `fits` recursively requires `room` at each node and trims both dimensions by the same fraction. A stop can be any suitable rectangle. The graph application uses empty leaves. The lower estimate takes $W_i$ as a real sequence and uses its terms only through height $h$.

[Challenge](../lean/palomar/Quilt/Challenge.lean) and [Solution](../lean/palomar/Quilt/Solution.lean) share the target statements named by the [comparator](../lean/palomar/Quilt/comparator.json). See the [manuscript labels](paper_labels.tsv) and [proof dependencies](paper_routes.tsv).

The graph theorem is a manuscript result. Obtaining the split conditions from a decomposition, folding rectangles, converting continuous margins to tracks, opening and routing terminals, the tree of meshes construction, extraction of surviving subtrees and the random walk estimates are outside the Lean proof. The finite tests check instances of the construction.
