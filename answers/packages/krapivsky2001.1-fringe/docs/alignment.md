# The stopped fringe law

The [manuscript](paper.pdf) uses a clock of rate one for the harmonic kernel. A [state](../lean/FringeLaw/Defs.lean) lists each vertex's number of children. Its length increases at a birth. The new vertex occupies the first coordinate. The order of the other vertices is preserved. In the tail and mass declarations, index `k` counts births after the founding vertex, so the size is `k + 1`.

| Manuscript | Declaration in `FringeLaw` | Statement |
| :--- | :--- | :--- |
| Lemma 1 | `rateBounds` | The rate is at least one seventh and is less than the child count at positive counts. |
| Lemma 2 | `increasing` | The rate increases strictly. |
| Lemma 3 | `slope` | The rate divided by the positive child count tends to one. |
| Lemma 4 | `creditRule` | The identity $f(k)(1+G_{k+1}-G_k)=G_k$ holds at every child count. |
| Lemma 5 | `childSum` | The sum of discounted birth products up to a finite index is the stated harmonic difference. |
| Theorem 6 | `defective` | The discounted products sum to one quarter. |
| Lemma 7 | `oneJump` | The transfer applied to the potential equals the potential minus one. |
| Theorem 8 | `horizon` | The potential bounds every partial sum of survival probabilities. |
| Theorem 9 | `hazard` | The loss at each step is nonnegative and its product with size is at most seven times survival. |
| Theorem 10 | `integrable` | From a single founder the sum of survival probabilities is at most four thirds. |
| Theorem 11 | `distribution` | The differences are nonnegative and sum to one. |
| Lemma 12 | `monotoneDecay` | A nonnegative decreasing summable sequence is little-oh of the reciprocal index. |
| Theorem 13 | `noSquare` | Size squared times the stopped mass tends to zero. |

[Challenge](../lean/palomar/FringeLaw/Challenge.lean) fixes the statements for the recursion. [Solution](../lean/palomar/FringeLaw/Solution.lean) supplies their proofs. The [dependency table](paper_routes.tsv) refers to the numbered results of Section 3.

The interpretation by independent exponential clocks and the passage from graph frequencies to the stopped law are manuscript arguments. The branching process proof gives equality in the mean bound. The criterion for general limiting slopes, its critical boundary example and the logarithmic equivalent are outside the formal scope. [Exact checks](../checks/fringe.py) compare the recursion against labelled growth histories and evaluate the constant and shifted linear distributions.
