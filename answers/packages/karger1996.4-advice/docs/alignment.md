# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/CutAdvice/Challenge.lean) · [Solution](../lean/palomar/CutAdvice/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The namespace is `CutAdvice`. A finite type indexes internal vertices. The array `w` gives their capacities. The vectors `x` and `y` give capacities from the source and to the sink, and `z` gives the direct capacity. A skew array records signed internal flow. Theorem 2 abstracts one independent flow coordinate.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `parallelPath` | Tightness in an additive bound. |
| Theorem 2 | `pathProjection` | Optimality after adjoining an independent path coordinate. |
| Lemma 3 | `height` | Lower bound on the increment and equality of degrees. |
| Lemma 4 | `awayValue` | Capacity when the terminals are together. |
| Theorem 5 | `stars` | Precisely the singleton internal shores minimize that capacity. |
| Lemma 6 | `translates` | Uniform shift of all separating cuts. |
| Lemma 7 | `lift` | Feasible lift and its value. |
| Lemma 8 | `initial` | Source sign in an acyclic flow. |
| Theorem 9 | `restore` | Restoration of capacity after a sign-preserving reduction with nonnegative terminal entries. |
| Theorem 10 | `maximum` | Projection at the translated upper bound proves optimality. |
| Lemma 11 | `leafCuts` | Contribution of the terminal attachments. |
| Theorem 12 | `terminalStars` | Exact terminal minimum family under strict cut inequalities. |
| Lemma 13 | `sinkValue` | Equality of total inflow and outflow. |
| Lemma 14 | `tightStar` | Tightness of every entry of a full star. |
| Theorem 15 | `bothStars` | Saturation and the internal flow equations. |
| Theorem 16 | `equivalence` | Characterization of all internal restrictions. |
| Lemma 17 | `crossBound` | The value of a flow bounds its cut costs from below. |
| Lemma 18 | `halfUnit` | Strict threshold for integer capacities. |
| Lemma 19 | `returnValue` | Integral return amount under a nonincreasing cost. |

The construction of the instances, cut representations, auxiliary flows, use of max-flow min-cut, cycle cancellation, rounding, bounded search and complexity bounds are manuscript arguments. The [diagnostics](../checks/advice.py) test finite instances separately.
