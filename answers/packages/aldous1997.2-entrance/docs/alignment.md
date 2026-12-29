# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/Entrance/Challenge.lean) · [Solution](../lean/palomar/Entrance/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `Entrance`. Finite arrays use an arbitrary finite index type. Limits use sequences indexed from zero. In the exploration the scaled weight is $y_i=q x_i$, and `marked` includes all arrivals by the specified time, even at equality.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `queueIdentity` | The service recursion reaches its specified level for the first time at its stationary horizon, for arbitrary real clock times. |
| Lemma 2 | `curvature` | The truncated sum of cubes is bounded by a second difference of the mean. |
| Lemma 3 | `driftTest` | A low point and an endpoint bound control the truncated sum and the absolute mean at unit time. |
| Lemma 4 | `scaleBound` | The truncated sum controls the full cubic moment and the drift error. |
| Lemma 5 | `squareBudget` | A bound for every prefix at every large time implies a finite square sum with its drift bound. |
| Theorem 6 | `identify` | On an arbitrary measure space, integral equality under the stated path bounds and positive event identifies the drift and eliminates all jumps. |
| Lemma 7 | `inputLimits` | Conversion of the exploration limits into the moment, time and maximum-weight limits. |

In Theorem 6, `B` denotes the path $F$ of the comparison, instantiated in the manuscript by the negative of Brownian motion with parabolic drift. The event `late` uses a strictly positive uniform margin for the early values, which are bounded above by $M$. This is equivalent to the strict inequality for their supremum. The hypothesis on $N$ uses a least upper bound and permits paths whose maximum is not attained.

The marking law, the convergence in distribution of the exploration, the estimates of stochastic fluctuations, the facts about Brownian motion and the application to graph component masses are outside the formal statements. The sufficiency direction uses Aldous's published theorem.
