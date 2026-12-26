# Statement correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/Permeability/Challenge.lean) · [Solution](../lean/palomar/Permeability/Solution.lean) · [Metadata](../lean/palomar/Permeability/formalization.yaml)

[Broadbent and Hammersley](https://doi.org/10.1017/S0305004100032680) define distinct walks by bonds, self-avoidance by vertices and outlikeness by equality of all counts. Theorem 8 and the question following it concern the counts themselves. The exponential rate in Section 5 of the draft is a consequence of the full counts. The population measurements at one vertex carry no specification of joint outcomes at different vertices.

## Observations

[Defs](../lean/Permeability/Defs.lean) uses relations for open bonds. Paths in a relation are reflexive transitive reachability. The distance used to index the spheres belongs to the full graph. In [Observation](../lean/Permeability/Observation.lean), `metric` and `metric_minimal` apply to the full graph, including the existence of paths attaining each distance. For a subrelation of open bonds only the upper bound on the increase of distance along one step is needed.

* `Fringe` assigns a base to each vertex. Horizontal edges within the observer’s cell are allowed only for an observer at its base. `confinement` gives an already reachable representative of maximal radius and access to the base. In `same_hits`, reaching the representative supplies the sphere event by discrete intermediate values. `same_finiteness` bounds the resulting wet set by a finite union of finite cells. Compare different horizontal edge choices via deletion.
* [Ports](../lean/Permeability/Ports.lean) treats the cell of Section 4. For `near_hits`, the additional edges are just the horizontal ones and their endpoints have observer distance $M$. For `far_hits`, $I$ includes the whole cell, $K$ marks its ports, $R$ contains exterior edges and the other relations contain all the internal edges. Only the transfer relation on $K$ matters. The lemma `reverse_ports` applies the reflection to an undirected configuration. The radius cut in the manuscript specifies which coupling to use.

The proofs apply to deterministic edge states. Passing to probabilities, establishing the cell hypotheses in the constructed graphs and separating vertex types by the order of vanishing of the finiteness probability are manuscript arguments.

## Words and walk counts

[Cells](../lean/Permeability/Cells.lean) evaluates the simple-walk recursion `paths` at the explicit cells of Section 2 by kernel reduction. It excludes every visited label when extending a walk. In `terminal_time` a bounded-step sequence of radii and a visit to the terminal layer on consecutive steps imply the repeat-time bound. The argument of `touch_time` only needs one visit. The manuscript uses the girth to bound the closed segment between visits to the repeated vertex.

In [Decode](../lean/Permeability/Decode.lean), `shell_window` recovers the two ends of a centered word at each step. For `response` the index zero is the first differing length $N$ of the cells. Take $B$ to be the walk counts for the tree with type-zero cells only, shifted by $N$, and $F$ to be the shifted coefficients of $A_1-A_0$. All computations use integers since the difference can be negative. The statements `decode`, `full_window` and `periodic_decode` give the equivalences and sufficiency of the cutoff for any nonzero leading coefficient. Section 3 proves the decomposition into shells and supplies the words witnessing sharpness.

## Component partitions and path lists

[Panels](../lean/Permeability/Panels.lean) uses the graphs in [Figure 5 of Aliste-Prieto et al.](https://doi.org/10.37236/10018) with labels shifted down by one. Edge $67$ in the paper is the switch. The value $g$ records its state. The statement `panel_switch` checks that the label map and the reordering of the other edges are bijections and that the endpoint pairs correspond after contraction when open or deletion when closed. Parallel pairs after contraction retain separate edge indices. This gives the finite input for the coupling of Section 5.

The statement `packing_gap` is an exact equality of natural numbers. At a new letter, the radix factor starts a path and the adjacency term allows the preceding path to continue. The used-label bit mask prevents repetition. Section 5 proves the bound that prevents carries and explains how the resulting coefficients compare all gap assignments. The strict comparison of generating series radii is in the manuscript.

## Statistical recovery

[Recovery](../lean/Permeability/Recovery.lean) proves the overlap identity in Section 6 for finite sets of bonds and identifies cardinalities across different bond universes. In the simple case, the common incident set for distinct vertices has size at most one. The statements `joint_lower`, `covariance` and `threshold` give the uniform separation and its tolerance to estimation errors. The independent-trial concentration bound is [Hoeffding’s Theorem 1](https://doi.org/10.1080/01621459.1963.10500830).

[Decision](../lean/Permeability/Decision.lean) treats finite observations with real masses. The state in `moment` can be the full history, so the conditional law can vary with every previous observation. Apply `adaptive_mean` to a normalized score and `adaptive_bound` to its square and to each cross product. The variance bound `concentration` concerns the unnormalized sum over neighboring bit vectors. In `decision`, take $H$ to be all bit vectors, $I$ their coordinate labels and $B=|I|$. Each neighbor is obtained by flipping one bit. Use $a=A$ from the manuscript and $E=BV+B^2(U-1)$. Dividing by $aB^2|H|$ gives the uniform-prior success bound. The statement uses domination of measures and does not require common support. The one-trial graph estimates, the construction with known individual data, the affinity estimate and the asymptotic choices are proved in Section 7.

## Independent computations

[Exact checks](../checks/permeability.py) enumerate states of small cells, complete binary layers by switches, inspect short cycles and count walks. The shell formula is tested by advancing the boundary of a trivalent tree. The panel calculation enumerates spanning subgraphs by component sizes and counts path lists via permutations and binomial coefficients. The active-set checks invert containment probabilities, compare to direct enumeration, verify cancellation between disjoint switches and count configurations conditional on the absence of isolated vertices by inclusion and exclusion. These finite computations do not substitute for the uniform bounds in the manuscript.
