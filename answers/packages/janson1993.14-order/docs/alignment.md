# Formal statements and scope

The [Challenge](../lean/palomar/TopOrder/Challenge.lean) and [Solution](../lean/palomar/TopOrder/Solution.lean) use the namespace `TopOrderChallenge`. The [library](../lean/TopOrder) uses `TopOrder`. See the [manuscript](paper.pdf) and [proof dependencies](paper_routes.tsv).

## Definitions

The real functions `middle` and `far` are $B_i$ and $C_i$ with arguments $k,i$. The function `near` is $\rho_k$. The function `loss` takes arguments $a,b,c,u,t$ in that order. The row at excess $r$ has index set $S_r=\{1,\ldots,2r\}$. The normalized arrays extend by zero outside it. The matrix action `act` uses a finite source set and returns a function on all natural indices.

The determinant `gap` takes rows $h,e$ followed by indices $i,j$ and means $h_i e_j-e_i h_j$. The predicate `ordered` requires nonnegative determinants on strictly increasing pairs. The predicate `minors` takes the source set before the target set and compares matrix rows at increasing target indices on increasing source columns.

## Statement map

| Manuscript | Lean | Content |
| --- | --- | --- |
| Lemma 1 | `halfStep` | The discriminant test applies to consecutive entries with positive middle values. |
| Lemma 2 | `coefficientRatio` | The coefficient difference identity and an inequality give a ratio bound. |
| Lemma 3 | `lossMono` | The fractional loss increases weakly under the indicated comparison. |
| Lemma 4 | `compareLoss` | Strict diagonal comparison transfers to consecutive losses. |
| Lemma 5 | `lastLoss` | The endpoint fractions are strictly ordered. |
| Lemma 6 | `crossing` | The overlapping minor of the safe transform is positive. |
| Lemma 7 | `expandGap` | The finite expansion restricts the sum to increasing index pairs. |
| Lemma 8 | `gain` | Returning the omitted mass gives a strict determinant increase. |
| Theorem 9 | `propagate` | Positive determinants and strict growth follow under the transform and loss hypotheses. |
| Theorem 10 | `strictLimit` | Pointwise column limits yield strict decrease with positive rational bounds in the application. |
| Lemma 11 | `enclosure` | The increment comparison bounds the limit by finite row values. |

## Application

Theorem 10 takes real arrays and matrices with natural indices. Its hypotheses require the initial order, lower triangularity with unit diagonal, nonnegative minors, the safe update, positive masses, strict loss comparison, and convergence of the normalized columns. The manuscript instantiates these with $H=h/M$, $E=e/M$ and the scaled safe transform. The normalized determinant in Lean is exactly $D_r(i,j)$. The proof applies from $r=2$ with $j\le2r$. Lemma 11 applies separately to each column from any excess at which the column is present.

The manuscript supplies the generating functions, concrete half steps, coefficient and loss comparisons, matrix scalings, probability limits, and error rate. The [polynomial certificates](../checks/certificates.py) verify signs after rational substitutions in the discriminant, convolution and diagonal loss calculations. These expansions run outside Lean. The [finite checks](../checks/verify.py) use exact endpoint allocations and an independent recursion that omits self transitions inside complex components.
