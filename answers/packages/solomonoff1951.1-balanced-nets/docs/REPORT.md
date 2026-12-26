# Statement correspondence

[The manuscript](paper.pdf) treats finite directed reachability. The [challenge](../lean/palomar/BalancedNets/Challenge.lean) states the results in the namespace `BalancedNetsChallenge`. The [solution](../lean/palomar/BalancedNets/Solution.lean) applies the corresponding declarations in `BalancedNets`.

## Model and quantifiers

In [Defs](../lean/BalancedNets/Defs.lean), `Route g x y t` permits stopping at the current point with unused time. A route has length at most $t$. Repeating vertices cannot improve the earliest arrival. `reached` includes the seeds through the zero-edge route. The source’s term “weak connectivity” follows the direction of the lines and counts the starting point.

A `Draw` gives nonnegative weights of total one on finite sets of vertices. The support may include the empty set. `row p d` takes the union of $d$ independent draws. For ordinary lines, a draw returns a singleton, so repeated destinations contribute one vertex and self-loops are allowed. `mass` multiplies the row probabilities for a fixed assignment. `assign σ d` places the value $d_i$ at $\sigma(i)$. Averaging over all permutations in `chance` gives the probability of hitting the specified set. Equal numerical entries retain distinct labels.

| Manuscript | Lean statement and proof |
| --- | --- |
| Sections 1 and 2 | [Weights](../lean/BalancedNets/Weights.lean) proves `mass_sum` by multiplying normalized row sums. [Meaning](../lean/BalancedNets/Meaning.lean) proves `uniform_full`, `uniform_cap` and `fraction_eq`. The latter gives the explicit expected cardinality over permutations and nets, divided by $N$. [Routes](../lean/BalancedNets/Routes.lean) proves `reach_final` by growth of the set of vertices that can reach a given target. |
| Theorem 1 | [Permutation](../lean/BalancedNets/Permutation.lean) proves `hit_transfer`, including a zero horizon, overlap and ties after exchanging adjacent degrees. [Bound](../lean/BalancedNets/Bound.lean) proves `transfer_bound` with both sides multiplied by $N(N-1)$. Distinct labels imply $N\ge2$. In `hit_transfer_strict` the avoidance probability is strictly between zero and one. |
| Theorem 2 | [Exact](../lean/BalancedNets/Exact.lean) proves `exterior_chance` by conditioning on the label of the sole target. `transfer_exact` gives the gain times $N$ after cancellation of the unaffected terms. |
| Theorem 3 | [Allocation](../lean/BalancedNets/Allocation.lean) constructs a balanced list of any budget on a nonempty vertex set in `balanced_exists`. `hit_extrema` and `fraction_extrema` compare arbitrary lists of the same total. [Extremes](../lean/BalancedNets/Extremes.lean) gives both equality criteria in `hit_endpoints` and `fraction_endpoints`. `fraction_transfer_interior` in [Bound](../lean/BalancedNets/Bound.lean) uses one non-seed with interior inclusion probability. `fraction_transfer_strict` obtains this condition from positive weight at each singleton. |
| Corollary 4 | [Extremes](../lean/BalancedNets/Extremes.lean) proves `concentrated_chance` and `uniform_minimum`. The equalities multiply through by $N$ and $N^2$ respectively. The distribution is uniform on vertices for the latter. |
| Theorem 5 | [Layers](../lean/BalancedNets/Layers.lean) shows that changing rows of the observed frontier preserves the history. [Occupancy](../lean/BalancedNets/Occupancy.lean) expands the indicator of an exact set by inclusion and exclusion. [Transition](../lean/BalancedNets/Transition.lean) proves `frontier_law` for the joint event, including a history of probability zero. [Tracing](../lean/BalancedNets/Tracing.lean) groups subsets by size in `uniform_transition`. `constant_fraction` sums the count law against the reached fraction. |

## Transfer proof

[Bridge](../lean/BalancedNets/Bridge.lean) defines `Block` as the failure constraints of equation (3). `room_add` rules out earlier arrival at the first position by using a row at the later one. `safe_add` accounts for a walk using both new rows. The proof erases excursions by keeping the last departure from a row. It covers tied arrivals and vertices unreachable within the horizon.

[Rectangles](../lean/BalancedNets/Rectangles.lean) proves the product formula `delta_box` and monotonicity `gain_mono`. [Pairing](../lean/BalancedNets/Pairing.lean) gives the nested event difference in `bad_step`, then uses descending induction in `delta_bad`. [Resampling](../lean/BalancedNets/Resampling.lean) exchanges a row with an independent copy to compute the average over the unexposed rows. `difference_lower` keeps the contribution where the fixed draws miss the target set. [Bound](../lean/BalancedNets/Bound.lean) counts ordered placements of a seed and target by reindexing permutations.

## Exact checks

[Tracing](../checks/tracing.py) constructs each labelled net directly from the tuple of destinations and traces directed edges. It compares the law at each time with a frontier recursion. The recursion keeps the reached set, the current frontier and the remaining degree multiset. It chooses the frontier labels without replacement and uses the containment law in equation (5). The formal transition fixes the assignment first. The implementation of deferred label sampling and the numerical examples are checked by enumeration.

For the example $N=4$, $r=2$ of [Solomonoff (1952), pp. 156–157](https://doi.org/10.1007/BF02477714), the terminal probabilities in increasing order are $(16,36,81,123)/256$. The mean fraction is $823/1024$. After $N-1$ transitions the pair $(3,4)$ has mass $(9/16)(5/8)(7/16)=315/2048$. Using only diagonal terms at that time would omit these nets. The next transition moves this mass to $(4,4)$.

The small-net checks cover uniform destinations, unequal probabilities, set-valued draws and degenerate target probabilities. They include a difference between expected reach and a count tail. With one seed and $N=4$, balancing $(2,0,0,0)$ to $(1,1,0,0)$ lowers the probability of reaching at least three vertices from $3/32$ to $1/16$.

## Literature and scope

[Solomonoff and Rapoport (1951)](https://doi.org/10.1007/BF02478357) specify the constant-density tracing problem and suggest an average interpretation. The [author’s scan of Solomonoff (1952)](https://www.raysolomonoff.com/publications/exactneuralnets.pdf) gives the exact finite chain in equation (8). The [occupancy result of Rapoport (1951)](https://doi.org/10.1007/BF02478359) supplies its transition. [Carayol and Nicaud (2012), equation (1)](https://doi.org/10.4230/LIPIcs.STACS.2012.194) give the final size law in the automaton model, citing [Liskovets](https://doi.org/10.1007/BF01070908). [Penrose (2016), Section 1](https://doi.org/10.1017/jpr.2015.8) treats the random directed multigraph with independent outdegrees.

[Kuulasmaa (1982), Theorem 2.1](https://doi.org/10.2307/3213827) gives an avoidance comparison for locally dependent random graphs. [Ball, Sirl and Trapman (2010), Appendix E, Theorem 6](https://nottingham-repository.worktribe.com/OutputFile/1012380#page=39) give the finite version. [Miller (2008), Lemma 2](https://doi.org/10.1239/jap/1214950363) conditions on the other rows to compare paths. [Lefèvre and Picard (1993)](https://doi.org/10.2307/1427496) compare epidemic outcomes by factorial moment orders. [Tong (1997)](https://doi.org/10.2307/3215177) considers majorization of contacts of a given susceptible individual.

Here the fixed list and uniform assignment couple the degrees of distinct rows. The comparison concerns transfers between entries of that list. The extremal conclusions allow a nonuniform destination law common to all vertices. They use independence between draws and uniform assignment of the list. The conditional frontier formula applies to a fixed assignment.
