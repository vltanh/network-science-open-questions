# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/GreedyPeel/Challenge.lean) · [Solution](../lean/palomar/GreedyPeel/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The library namespace is `GreedyPeel`. The comparison namespace is `GreedyPeelChallenge`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `insertion` | Insertion of a minimum degree vertex in a symmetric nonnegative array bounds the sum of degrees on each subset of the old vertices. |
| Lemma 2 | `stepCounts` | The quotient defining the new degree determines whether every current vertex of lowest degree can receive an edge. |
| Lemma 3 | `domination` | For a fixed initial bound the maximal recurrence dominates every legal sequence of totals and integer insertion degrees. |
| Lemma 4 | `low` | If the initial maximal degree is zero or one it bounds all subsequent maximal degrees. |
| Theorem 5 | `envelope` | Along the maximal recurrence the reciprocal growth parameter is nondecreasing and its increase is bounded by a telescoping difference. The final degree satisfies both bounds. |
| Theorem 6 | `outside` | For a sequence of degree sums with the indicated update rules, cumulative charges bound every insertion degree and the final degree sum. |
| Lemma 7 | `restart` | The loss from omitting a specified number of vertices at the starting index has an explicit upper bound. |
| Lemma 8 | `cap` | Summing the minimum of a rank and a degree cap gives a sharp bound on ordered contributions. |
| Lemma 9 | `interval` | A real intermediate value gives at most the larger adjacent normalized quadratic value. |
| Lemma 10 | `threshold` | Adjacent integer values change order at the quadratic threshold. |

In `insertion`, the degree of the inserted vertex is its weight into the old set. A zero diagonal at that vertex makes this equal to its degree after insertion. In `maximal` and `legal`, index zero corresponds to size $k$ and index $t$ to size $k+t$. Degree sums are real numbers. Integer degrees and the paired floor inequalities in `maximal` specify the rounding exactly. The hypothesis $j_i\le i$ follows in graphs from simplicity. The quantity `phase x q j` evaluates $T_i$ with $x=i-1$. In `charge`, index zero corresponds to the start of the designated interval. In `interval` and `threshold`, $b=2y$ gives the application.

The manuscript gives the realization by nearly regular graphs, derives the sequences for the chosen optimal set, uses the real cap and handles saturation, and proves the endpoint and the main asymptotic theorem. The comparison targets do not cover these arguments or the Python tests.
