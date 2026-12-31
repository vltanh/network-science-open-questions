# Lean formalization

[Paper](paper.pdf) · [Joint statements](../../steger1999.5-dense/checks/Joint/Challenge.lean) · [Joint proof](../../steger1999.5-dense/checks/Joint.lean) · [Joint comparator](../../steger1999.5-dense/checks/Joint/comparator.json) · [Replay instructions](../README.md#formal-scope-and-verification)

## Results in the introduction

The sampler limits in `RegularOrders` use the enumeration hypothesis `regularEnumeration` stated below.

| Result | Proof | Lean declarations and scope |
| --- | --- | --- |
| Main theorem, accuracy of the sampler | Section 2 | `totalVariation` and `relativeUniform` give the total variation and pointwise bounds. The latter applies in particular when $d=o(\sqrt n)$. |
| Theorem A, sharp threshold | Section 3 | `relativeUniform` treats the lower side and `supercriticalTargets` gives the highly connected examples above the threshold. |
| Theorem B, logarithmic correction | Section 4 | `criticalTargets` gives the one-sided estimate for the near-critical examples. |
| Theorem C, largest ratio | Section 5 | `rootMaximum` and `growingMaximum` give the extreme rates. `rootClique` and `growingClique` treat the examples with cliques. |

## Objects and hypotheses

A graph is a [finite set of pairs](../../steger1999.5-dense/lean/EdgeOrders/Defs.lean) of labels in `Fin n` with the smaller label first. Each legal unused point pair occurs once in `choices`. The recursion `draw` averages over those pairs, with mass zero at a failed step. `finish G G` equals the one-run probability $A(G)$ by [`samplerProbability`](../../steger1999.5-dense/checks/Joint.lean#L2016). Independent retries give $P(G)=A(G)/s$ by summing $(1-s)^k A(G)$ over $k\ge0$, where $s$ is `successMass`. The `retry` argument of `likelihood` selects $NP(G)$ when true and $NA(G)$ when false.

[Rank orders](../lean/RankTilt/Defs.lean) are bijections from ranks to sites. For a fixed target a site is an edge, and rank zero is the final edge inserted. [`EdgeOrders.orderRanks`](../../steger1999.5-dense/lean/EdgeOrders/RankPaths.lean#L185) connects the recursive sum with this convention. The graph interaction bound includes the site itself in its contact set. [`EdgeOrders.lineModel`](../../steger1999.5-dense/lean/EdgeOrders/Lines.lean#L75) gives the line graph on distinct adjacent sites for the pair tilt.

The sampler is defined for $1\le d<n$ and $nd=2m$. In every asymptotic use of the count below, $n\to\infty$ and $1\le d\le n-2$ eventually. Write $N$ for the cardinality of `targets n d` and $M=\binom n2$. The external hypothesis `regularEnumeration` is the regular case of the [Liebenau and Wormald enumeration formula, p. 2](https://arxiv.org/pdf/1702.08373v3#page=2),

$$
N/N_0\to1,\qquad
N_0=\mathrm{e}^{1/4}\binom{n-1}{d}^{n}\binom{M}{m}\bigg/\binom{2M}{2m}.
$$

The finite estimates [`finiteBulk`](../../steger1999.5-dense/checks/Joint.lean#L495) and [`graphUpper`](../../steger1999.5-dense/checks/Joint.lean#L882) use the explicit expression `EdgeOrders.regularCount` for $N_0$. The assumption enters when converting this scale to $N$ asymptotically.

## Sampler results

These comparisons are in `RegularOrders`. The threshold assumptions with a strict limsup or liminf are expressed by an eventual fixed margin in $d/\sqrt n$.

| Statement | Lean | Conclusion |
| --- | --- | --- |
| Sampling law | [`feasibleLaw`](../../steger1999.5-dense/checks/Joint.lean#L2222), [`samplerProbability`](../../steger1999.5-dense/checks/Joint.lean#L2016), [`exactMatching`](../../steger1999.5-dense/checks/Joint.lean#L2080) | Nonempty family, positive success, normalization and exact degree-one law. |
| Relative error | [`relativeEvents`](../../steger1999.5-dense/checks/Joint.lean#L2103) | Uniform bounds for individual graphs and for all nonempty events are equivalent. |
| Theorem 1, total variation | [`bulkThroughScale`](../../steger1999.5-dense/checks/Joint.lean#L524), [`totalVariation`](../../steger1999.5-dense/checks/Joint.lean#L551) | A uniform floor through $d=O(n^{2/3})$, then success tending to one and variation tending to zero if $d=o(n^{2/3})$. |
| Exceptional set | [`exceptionalBound`](../../steger1999.5-dense/checks/Joint.lean#L2159), [`typicalRatios`](../../steger1999.5-dense/checks/Joint.lean#L2191) | Uniform mass at most $2h$ and output mass at most $2h+\mathrm{TV}$ for $h=\sqrt{\mathrm{TV}}+1/(n+1)$. Elsewhere the relative error is at most $h$. |
| Theorem 7, below $c_*$ | [`relativeUniform`](../../steger1999.5-dense/checks/Joint.lean#L1181) | Uniform relative convergence for $A$ and $P$. |
| Theorem 7, above $c_*$ | [`supercriticalTargets`](../../steger1999.5-dense/checks/Joint.lean#L1985) | Exponential overrepresentation for a $d$-vertex-connected target when $d\le n/2$. |
| Theorem 7, at $c_*$ | [`criticalTargets`](../../steger1999.5-dense/checks/Joint.lean#L1881) | Unbounded likelihood on $d$-vertex-connected targets when $d-c_*\sqrt n-c_*^2\log d\to+\infty$. |
| Theorem 11, $d\sim c\sqrt n$, $c>0$ | [`rootMaximum`](../../steger1999.5-dense/checks/Joint.lean#L1814), [`rootClique`](../../steger1999.5-dense/checks/Joint.lean#L1842) | The limiting logarithmic rate per degree is $J(c)$ for the maximum and for every sequence containing a clique of size $d$. |
| Theorem 11, $d/\sqrt n\to\infty$, $d=o(n)$ | [`growingMaximum`](../../steger1999.5-dense/checks/Joint.lean#L1828), [`growingClique`](../../steger1999.5-dense/checks/Joint.lean#L1859) | The logarithm divided by $d^3/n$ tends to $2$ in each case. |

## Proof guide

| Paper | Lean | Content |
| --- | --- | --- |
| Lemma 2 | [`EdgeOrders.difference`](../../steger1999.5-dense/lean/EdgeOrders/Swaps.lean#L21), [`RankTilt.difference`](../lean/RankTilt/Weights.lean#L24) | Mixed-difference identity for sign-changing tests. |
| Lemma 3 | [`RankTilt.kernelSum`](../lean/RankTilt/Kernel.lean#L115) | Exact covariance sum $(1-m^{-2})/12$. |
| Proposition 4 | [`finitePairFloor`](../../steger1999.5-dense/checks/Joint.lean#L2029) | [`RankTilt.pairLaw`](../lean/RankTilt/Likelihood.lean#L132) applied to the line graph under $200(d-1)^2\sum_{t=1}^m 1/t\le m$. |
| Proposition 5 | [`EdgeOrders.restartBound`](../../steger1999.5-dense/lean/EdgeOrders/Points.lean#L83) | A pointwise floor gives success and total variation bounds. |
| Lemma 6 | [`RankTilt.quadraticBound`](../lean/RankTilt/Quadratic.lean#L100) | Truncated exponential moment for a Bernoulli quadratic form. |
| Proposition 8 | [`RankTilt.criticalOptimization`](../lean/RankTilt/Bracket.lean#L13), [`RankTilt.criticalBracket`](../lean/RankTilt/Bracket.lean#L127) | Uniqueness, attainment and rational bounds for $z_*$ and $c_*$. |
| Proposition 9 | [`EdgeOrders.cliqueLower`](../../steger1999.5-dense/lean/EdgeOrders/Clique.lean#L146) | Likelihood floor from terminal sets supported on cliques. |
| Lemma 10 | [`EdgeOrders.weightedCount`](../../steger1999.5-dense/lean/EdgeOrders/LayoutCount.lean#L150) | Weighted count of simple realizations of residual degrees. |

[`graphSmooth`](../../steger1999.5-dense/checks/Joint.lean#L636) and [`graphPenalty`](../../steger1999.5-dense/checks/Joint.lean#L850) lead to [`graphUpper`](../../steger1999.5-dense/checks/Joint.lean#L882) under explicit parameter conditions. In `moveRegime` a fraction $\tau$ of sites may be unavailable for displacement. [`pointEnvelope`](../../steger1999.5-dense/checks/Joint.lean#L955) takes $\alpha=\delta=(\log(8\lambda))^{-5}$ and $\tau=\gamma=(\log(8\lambda))^{-2}$. The ceiling in `EdgeOrders.spill` costs $O(\log n)=o(q)$ in the exponent for $q>q_0$. [`finiteSubcritical`](../../steger1999.5-dense/checks/Joint.lean#L1061), [`rootExtremeUpper`](../../steger1999.5-dense/checks/Joint.lean#L1313) and [`growingExtremeUpper`](../../steger1999.5-dense/checks/Joint.lean#L1401) give uniform bounds.

[`RankTilt.typicalProfiles`](../lean/RankTilt/DegreeSample.lean#L257) and [`EdgeOrders.weightedCount`](../../steger1999.5-dense/lean/EdgeOrders/LayoutCount.lean#L150) supply even residual degree sums and simple realizations. [`windowLower`](../../steger1999.5-dense/checks/Joint.lean#L1542) and [`criticalLower`](../../steger1999.5-dense/checks/Joint.lean#L1599) retain the logarithmic correction. The clique estimates [`rootExtremeLower`](../../steger1999.5-dense/checks/Joint.lean#L1629), [`growingExtremeLower`](../../steger1999.5-dense/checks/Joint.lean#L1677) and [`denseExtremeLower`](../../steger1999.5-dense/checks/Joint.lean#L1704) cover fixed multipliers, diverging multipliers at $d=o(n)$ and the remaining range up to $n/2$. [`EdgeOrders.connectedClique`](../../steger1999.5-dense/lean/EdgeOrders/ConnectedClique.lean#L117) constructs the targets. The predicate `robust G d` excludes a cut after deleting fewer than $d$ vertices by testing Boolean colorings constant along surviving edges.

## RankTilt

[Statements](../lean/palomar/RankTilt/Challenge.lean) · [Proofs](../lean/palomar/RankTilt/Solution.lean) · [Comparison](../lean/palomar/RankTilt/comparator.json) · [Statement index](../lean/palomar/RankTilt/formalization.yaml) · [Proof dependencies](paper_routes.tsv)
