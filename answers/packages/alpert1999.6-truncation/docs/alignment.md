# Manuscript and Lean

[Shared definitions](../lean/TailCut/Defs.lean) take a class assignment as a function on a finite vertex type. The mode set is finite, with no built-in eigenvalue ordering. The retained set may be arbitrary. For ordered eigenvalues the first $d$ indices give the truncation in the paper.

| Manuscript | Declaration in `TailCut` | Scope |
| --- | --- | --- |
| Lemma 1 | `traceIdentity` | Equality of the weighted mode energy and the sum of entries within classes. |
| Lemma 2 | `scoreIdentity` | Exact relation between filled cost and shifted score for orthonormal rows. |
| Theorem 3 | `bracket` | Nested lower and upper costs for nonnegative masses and nested retained sets. |
| Theorem 4 | `approximation` | Relative guarantee from the tail endpoints given the filled-cost comparison. |
| Lemma 5 | `support` | Attainable maximum of a linear objective on a box of diagonal entries. |
| Lemma 6 | `leafEquality` | Equality case for a budget with a strictly largest weight. |
| Lemma 7 | `pathError` | Absolute error estimate for the path equation with bounded column sums. |
| Lemma 8 | `parameters` | Bounds on the leaf amplitude and penalty from spectral and norm bounds. |
| Lemma 9 | `barrier` | Every feasible low-cost tree profile with small projection error has a large penalty. |
| Theorem 10 | `treeOptimum` | Exact cost for feasible profiles beating or tying the trial score under the stated error and parameter bounds. |
| Theorem 11 | `expansion` | Quadratic lower bound for a cut satisfying the expansion, balance, projection and trial inequalities. |

[Challenge](../lean/palomar/TailCut/Challenge.lean) and [Solution](../lean/palomar/TailCut/Solution.lean) use matching definitions and theorem statements. The [comparator](../lean/palomar/TailCut/comparator.json), [numbered results](paper_labels.tsv) and [proof dependencies](paper_routes.tsv) identify the correspondence.

In the tree statements `Profile` records membership of the second center and the counts of first leaves, second neighbors, tail vertices and path crossings. Feasibility encodes necessary constraints on these counts. The expansion theorem uses real inequalities for the enlarged construction and its own penalty scale.

The main theorem is a manuscript result. Selecting global optima, the matrix reductions for the completion test, the graph constructions, their spectral analyses, the passage from graph cuts to profiles, verification of the hypotheses on the actual graphs and the asymptotic interpretation lie outside the Lean proofs.
