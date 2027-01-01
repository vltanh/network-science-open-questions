# Statement correspondence

[Challenge](../lean/palomar/CliqueSubdivisions/Challenge.lean) specifies the mathematical objects. [Solution](../lean/palomar/CliqueSubdivisions/Solution.lean) imports the library proofs. Every target below is in the namespace `CliqueSubdivisionsChallenge`.

## Graph and observation conventions

The vertex labels form `Fin n`. An edge index is an unordered pair of distinct labels. A uniform permutation reveals its first $m$ edges at step $m$. The probability of each subset under independent sampling is the corresponding product of the edge and nonedge probabilities. The full core is the union of all induced sets of minimum degree at least two.

`Model` stores a bounded simple path in each direction. Choosing one orientation per undirected edge gives a subdivision, and reversal supplies the other orientation in the converse construction. `supply` and `demand` are upper degree counts. Thresholds below two repeat the order constraint for a target of minimum degree two. The stopping predicate includes failure at every earlier step.

## Probability and lengths

For the histogram the index $i$ records degree $i+4$. The count sequence is finitely supported, and the Poisson product has finite total mean. `Bare.AtParameter` specifies either edge law at $1+\epsilon=z/(1-e^{-z})$. With $g_z=nz^3$ the static bounds use $R_z=2\log(g_z)/z$. At a first step use $z=2\epsilon$. In both cases $g_z\sim8g$ and $R_z/r\to1$. Taking $\delta=\min(\eta,1)/16$ gives room in the factors $1+12\delta$ and $1-8\delta$. The window of Theorem C ensures this conversion holds uniformly.

The process proof uses tagged edges, insertion of one vertex, and independent waiting times on a product probability space. A finite schedule orders positive observations by degree and then time. Permutations and monotonicity recover arbitrary order and the zero counts at nonpositive limiting times. The measurable set in `joint_paths` can depend on the event. The manuscript deduces the closed-set criterion by testing the inverse image of a closed set and shrinking its neighborhood. The quantile and diagonal statements are manuscript deductions.

## Proof locations

`ForestFull` bounds the core profile. `BareFull` passes from the coefficient distribution to the entire count sequence. `BareRouting` and `LengthArrival` use the breadth-first search through degree-two vertices. `Pivot` proves the fixed-family result by the search in the appendix. `PivotMoment` and `PivotStepSqrt` bound the first-step bias for the length estimates. `ArrivalJoint`, `ExpClock` and `ArrivalPaths` give the joint laws. `GrowingNormal` transfers the normal law to subdivisions.

| Manuscript | Declaration | Meaning |
| --- | --- | --- |
| Main theorem | `fixed_clique_limit` | Uniform edge count, including the infinite endpoints. |
| Main theorem | `independent_clique_limit` | Independent edges, including the infinite endpoints. |
| Proposition on routing by degree rank | `necessary` | Each subdivision supplies the necessary core incidences. |
| Proposition on the degree histogram | `full_poisson` | Normalization and finite marginals of the Poisson product. |
| Theorem A | `full_histogram` | The full histogram at vanishing positive excess in both models. |
| Theorem A | `degree_comparison` | All qualifying targets at once, including the upper path length and separation estimates. |
| Theorem A | `tcl_iff` | The maximum order exceeds or equals a threshold exactly when the corresponding clique occurs. |
| Theorem A | `maximum_clique` | The largest order equals the greatest feasible order with high probability. |
| Theorem A | `uniform_tcl` | Poisson approximation uniform over clique orders. |
| Adjacent orders | `tcl_normal` | Normal transition at growing degree. |
| Adjacent orders | `adjacent` | The cutoff is the least crossing and the Bernoulli mixture controls every order event. |
| Theorem B | `gap_law` | The waiting times have unit exponential law. |
| Theorem B | `gap_independent` | The waiting times across degrees and arrival indices are independent. |
| Theorem B | `joint_tv` | Convergence for arbitrary count events at positive observation times. |
| Theorem B | `joint_paths` | The time change fixes nonpositive times and the right endpoint. The comparison is uniform over events. |
| Theorem B | `first_family_steps` | Simultaneous equality of the first subdivision step and the degree arrival for fixed families. |
| Theorem B | `first_clique_step` | First appearance of a clique subdivision. |
| Theorem B | `joint_gamma` | Joint distribution functions from sums of independent exponentials. |
| Theorem C | `first_lengths` | All targets through the power bound, with both path length inequalities at first appearance. |
| Theorem C | `growing_arrival_limit` | Normal law for the degree arrival when the demand b diverges with b^(D+1) = o(n). |
| Theorem C | `growing_normal` | Normal limit for the first step of a growing target. |
