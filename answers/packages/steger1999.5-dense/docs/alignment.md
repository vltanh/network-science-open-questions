# Lean formalization

[Paper](paper.pdf) · [Joint statements](../checks/Joint/Challenge.lean) · [Joint proof](../checks/Joint.lean) · [Joint comparator](../checks/Joint/comparator.json) · [Replay instructions](../README.md#formal-scope-and-verification)

## Objects and hypotheses

A graph is a [finite set of pairs](../lean/EdgeOrders/Defs.lean) of labels in `Fin n` with the smaller label first. Each legal unused point pair occurs once in `choices`. The recursion `draw` averages over those pairs, with mass zero at a failed step. `finish G G` equals the one-run probability $A(G)$ by [`samplerProbability`](../checks/Joint.lean#L2016). Independent retries give $P(G)=A(G)/s$ by summing $(1-s)^k A(G)$ over $k\ge0$, where $s$ is `successMass`. The `retry` argument of `likelihood` selects $NP(G)$ when true and $NA(G)$ when false.

[Rank orders](../../kim2006.2-pointwise/lean/RankTilt/Defs.lean) are bijections from ranks to sites. For a fixed target a site is an edge, and rank zero is the final edge inserted. [`EdgeOrders.orderRanks`](../lean/EdgeOrders/RankPaths.lean#L185) connects the recursive sum with this convention. The graph interaction bound includes the site itself in its contact set. [`EdgeOrders.lineModel`](../lean/EdgeOrders/Lines.lean#L75) gives the line graph on distinct adjacent sites for the pair tilt.

The sampler limits range over sequences with $n\to\infty$, $1\le d<n$ and $nd=2m$. Write $N$ for the cardinality of `targets n d` and $M=\binom n2$. The external hypothesis `regularEnumeration` is the regular case of the [Liebenau and Wormald enumeration formula, p. 2](https://arxiv.org/pdf/1702.08373v3#page=2),

$$
N/N_0\to1,\qquad
N_0=\mathrm{e}^{1/4}\binom{n-1}{d}^{n}\binom{M}{m}\bigg/\binom{2M}{2m}.
$$

The finite estimates [`finiteBulk`](../checks/Joint.lean#L495) and [`graphUpper`](../checks/Joint.lean#L882) use the explicit expression `EdgeOrders.regularCount` for $N_0$. The assumption enters when converting this scale to $N$ asymptotically.

## Sampler results

These comparisons are in `RegularOrders`. The threshold assumptions with a strict limsup or liminf are expressed by an eventual fixed margin in $d/\sqrt n$.

| Statement | Lean | Conclusion |
| --- | --- | --- |
| Sampling law | [`feasibleLaw`](../checks/Joint.lean#L2222), [`samplerProbability`](../checks/Joint.lean#L2016), [`exactMatching`](../checks/Joint.lean#L2080) | Nonempty family, positive success, normalization and exact degree-one law. |
| Relative error | [`relativeEvents`](../checks/Joint.lean#L2103) | Uniform bounds for individual graphs and for all nonempty events are equivalent. |
| Theorem 1, total variation | [`bulkThroughScale`](../checks/Joint.lean#L524), [`totalVariation`](../checks/Joint.lean#L551) | A uniform floor through $d=O(n^{2/3})$, then success tending to one and variation tending to zero if $d=o(n^{2/3})$. |
| Exceptional set | [`exceptionalBound`](../checks/Joint.lean#L2159), [`typicalRatios`](../checks/Joint.lean#L2191) | Uniform mass at most $2h$ and output mass at most $2h+\mathrm{TV}$ for $h=\sqrt{\mathrm{TV}}+1/(n+1)$. Elsewhere the relative error is at most $h$. |
| Theorem 2, below $c_*$ | [`relativeUniform`](../checks/Joint.lean#L1181) | Uniform relative convergence for $A$ and $P$. |
| Theorem 2, above $c_*$ | [`supercriticalTargets`](../checks/Joint.lean#L1985) | Exponential overrepresentation for a $d$-vertex-connected target when $d\le n/2$. |
| Theorem 2, at $c_*$ | [`criticalTargets`](../checks/Joint.lean#L1881) | Unbounded likelihood on $d$-vertex-connected targets when $d-c_*\sqrt n-c_*^2\log d\to+\infty$. |
| Theorem 3, $d\sim c\sqrt n$, $c>0$ | [`rootMaximum`](../checks/Joint.lean#L1814), [`rootClique`](../checks/Joint.lean#L1842) | The limiting logarithmic rate per degree is $J(c)$ for the maximum and for every sequence containing a clique of size $d$. |
| Theorem 3, $d/\sqrt n\to\infty$, $d=o(n)$ | [`growingMaximum`](../checks/Joint.lean#L1828), [`growingClique`](../checks/Joint.lean#L1859) | The logarithm divided by $d^3/n$ tends to $2$ in each case. |

## Proof guide

| Paper | Lean | Content |
| --- | --- | --- |
| Lemma 4 | [`EdgeOrders.difference`](../lean/EdgeOrders/Swaps.lean#L21), [`RankTilt.difference`](../../kim2006.2-pointwise/lean/RankTilt/Weights.lean#L24) | Mixed-difference identity for sign-changing tests. |
| Lemma 5 | [`RankTilt.kernelSum`](../../kim2006.2-pointwise/lean/RankTilt/Kernel.lean#L115) | Exact covariance sum $(1-m^{-2})/12$. |
| Proposition 6 | [`finitePairFloor`](../checks/Joint.lean#L2029) | [`RankTilt.pairLaw`](../../kim2006.2-pointwise/lean/RankTilt/Likelihood.lean#L132) applied to the line graph under $200(d-1)^2\sum_{t=1}^m 1/t\le m$. |
| Proposition 7 | [`EdgeOrders.restartBound`](../lean/EdgeOrders/Points.lean#L83) | A pointwise floor gives success and total variation bounds. |
| Lemma 8 | [`RankTilt.quadraticBound`](../../kim2006.2-pointwise/lean/RankTilt/Quadratic.lean#L100) | Truncated exponential moment for a Bernoulli quadratic form. |
| Proposition 9 | [`RankTilt.criticalOptimization`](../../kim2006.2-pointwise/lean/RankTilt/Bracket.lean#L13), [`RankTilt.criticalBracket`](../../kim2006.2-pointwise/lean/RankTilt/Bracket.lean#L127) | Uniqueness, attainment and rational bounds for $z_*$ and $c_*$. |
| Proposition 10 | [`EdgeOrders.cliqueLower`](../lean/EdgeOrders/Clique.lean#L146) | Likelihood floor from terminal sets supported on cliques. |
| Lemma 11 | [`EdgeOrders.weightedCount`](../lean/EdgeOrders/LayoutCount.lean#L150) | Weighted count of simple realizations of residual degrees. |

[`graphSmooth`](../checks/Joint.lean#L636) and [`graphPenalty`](../checks/Joint.lean#L850) lead to [`graphUpper`](../checks/Joint.lean#L882) under explicit parameter conditions. In `moveRegime` a fraction $\tau$ of sites may be unavailable for displacement. [`pointEnvelope`](../checks/Joint.lean#L955) takes $\alpha=\delta=(\log(8\lambda))^{-5}$ and $\tau=\gamma=(\log(8\lambda))^{-2}$. The ceiling in `EdgeOrders.spill` costs $O(\log n)=o(q)$ in the exponent for $q>q_0$. [`finiteSubcritical`](../checks/Joint.lean#L1061), [`rootExtremeUpper`](../checks/Joint.lean#L1313) and [`growingExtremeUpper`](../checks/Joint.lean#L1401) give uniform bounds.

[`RankTilt.typicalProfiles`](../../kim2006.2-pointwise/lean/RankTilt/DegreeSample.lean#L257) and [`EdgeOrders.weightedCount`](../lean/EdgeOrders/LayoutCount.lean#L150) supply even residual degree sums and simple realizations. [`windowLower`](../checks/Joint.lean#L1542) and [`criticalLower`](../checks/Joint.lean#L1599) retain the logarithmic correction. The clique estimates [`rootExtremeLower`](../checks/Joint.lean#L1629), [`growingExtremeLower`](../checks/Joint.lean#L1677) and [`denseExtremeLower`](../checks/Joint.lean#L1704) cover fixed multipliers, diverging multipliers at $d=o(n)$ and the remaining range up to $n/2$. [`EdgeOrders.connectedClique`](../lean/EdgeOrders/ConnectedClique.lean#L117) constructs the targets. The predicate `robust G d` excludes a cut after deleting fewer than $d$ vertices by testing Boolean colorings constant along surviving edges.

## EdgeOrders

[Statements](../lean/palomar/EdgeOrders/Challenge.lean) · [Proofs](../lean/palomar/EdgeOrders/Solution.lean) · [Comparison](../lean/palomar/EdgeOrders/comparator.json) · [Statement index](../lean/palomar/EdgeOrders/formalization.yaml) · [Proof dependencies](paper_routes.tsv)
