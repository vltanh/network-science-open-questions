# From edge orders to exceptional probabilities

[Manuscript](paper.pdf) · [AMS source](paper.tex) · [Standalone statements](../lean/palomar/CliquePacking/Challenge.lean) · [Graph statements](../checks/Pack/Challenge.lean) · [Graph proofs](../checks/Pack.lean)

## Main theorem

The sampler has one group of $d$ points at each vertex. An edge in a target is an increasing pair of labels in `Fin n`. The [joint sampler proof](https://github.com/vltanh/network-science-open-questions/blob/177295240152f36493e7ffe6645085bc489aed50/answers/packages/steger1999.5-dense/checks/Joint.lean) identifies the point-pair process with `finish G G` through `samplerProbability`. Thus `w` in `CliqueOrders.packedLower` is $NA(G)$ and `w/successMass` is $NP(G)$ by independent retries. A rank bijection numbers the final edge zero. The set of the first $q$ ranks in this indexing is the final segment $S_q$ of the paper.

The [graph comparator](../checks/Pack/comparator.json) checks the main theorem using the order and tilt libraries of [Vu-Le, Hexagon 2612.11281v1](https://hexagonmath.org/abs/2612.11281v1). Its statements import the joint library, without the packing proofs.

* `CliqueOrders.packedLower` uses the assumptions $n\to\infty$, eventual $1\le d$ and $nd=2m$, and $d/\sqrt n\to c>0$. In particular $2d\le n$ eventually. The parameter $u$ is positive and satisfies the critical equation, with `series 0 u`, `degreeMean u` and `multiplier u` denoting $Z(u),\mu(u)$ and $u/(2\mu(u)^{3/2})$. The threshold library proves existence and uniqueness. The quantifiers over $G$ and the clique family follow the choice of the constant and the baseline. The edge sets are `inside G D`. The normalized surplus is added before restarting.
* `CliqueOrders.connectedFamily` uses $d\ge2$, $nd$ even, $bd\le n$ and $d+b(d-1)<n$. Its witness belongs to `targets n d`. The definition `robust G d` requires that after any deletion of fewer than $d$ vertices, every Boolean coloring constant along the surviving edges is constant. This is the cut characterization of vertex connectivity. The construction iterates `Circle.expand` outside the existing cliques on a graph of order $n-b(d-1)$, invoking `expanded_solid` at each step. A labeling equivalence transfers the indexed cliques to disjoint vertex subsets.

Write $M=\binom n2$. The external hypothesis `RegularOrders.regularEnumeration` in the probability theorem is

$$
 N/N_0\to1,\qquad N_0=\mathrm e^{1/4}\binom{n-1}{d}^{n}\binom{M}{m}/\binom{2M}{2m}.
$$

This is the [regular enumeration formula of Liebenau and Wormald, preprint p. 2](https://arxiv.org/pdf/1702.08373v3#page=2). The connectivity and standalone comparisons are unconditional.

## Standalone estimates

The [library comparison](../lean/palomar/CliquePacking/comparator.json) checks the numbered inequalities and limit against the [proofs](../lean/CliquePacking/Comparison.lean). The [manuscript labels](paper_labels.tsv) and [audited declarations](paper_routes.tsv) give the proof dependencies.

| Result | Declaration in CliquePacking | Scope |
| --- | --- | --- |
| Lemma 1 | `residual` | Bound the available count from the leading square and the cubic energy budget. |
| Lemma 2 | `clip` | A factor of two at one rank bounds the smooth product by half the full product. |
| Theorem 3 | `packing` | Sum the weighted excess on disjoint final-edge events. |
| Lemma 4 | `shift` | Absorb the factor d into the logarithmic exponent. |
| Corollary 5 | `band` | For a bounded rounding error the original surplus tends to negative infinity while the ratio diverges. |

## Proof correspondence and limits

The graph proof uses the actual density on each rank order. The helper `profile_gap` obtains the cubic inequality by summing over endpoints. It applies Lemmas 1 and 2 before averaging. In `pay` the factor of two multiplies the excess over the smooth weight on the event that the final edge is in the chosen clique. The conditional average is evaluated on a maximal terminal set by `boundaryAverage`, `cliqueCompletion` and `prefix_bound`. The proof of `profiles` sums disjoint terminal sets, and `active` applies the degree series. This works directly with the excess. The text displays the restricted raw mass first and then bounds it by the excess. Both use the same termwise comparison.

Theorem 3 enters `combine` on orders of a single graph. The proof scales by $N_0$ until the last step. The smooth baseline there is the lower half of the smooth estimate of [Vu-Le, (6.1)](https://hexagonmath.org/pdf/2612.11281v1). The term used for $a_n$ is $N/N_0$ times the exponential of the negative bulk error. The estimates for the degree law, logarithmic loss and tangent use the pinned libraries through `typicalProfiles`, `rootProfiles`, `window_tangent` and `criticalCost`.

The paper specializes the earlier clique likelihood and typical-ratio results to $tK_{d+1}$, and gives the integer rounding arguments. The graph comparator concerns the main theorem. The specialization, sharpness of the packing size and rounding arguments are manuscript deductions. The [checks](../checks/examples.py) include rational enclosures of the coefficients, finite rounding examples and exhaustive deletion tests. The exact additive threshold is open.
