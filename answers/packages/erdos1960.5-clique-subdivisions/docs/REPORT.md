# Statement correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/CliqueSubdivisions/Challenge.lean) · [Solution](../lean/palomar/CliqueSubdivisions/Solution.lean) · [Definitions](../lean/CliqueSubdivisions/Defs.lean) · [Comparator](../lean/palomar/CliqueSubdivisions/comparator.json)

The main theorem is `fixed_clique_limit` and `independent_clique_limit` in `CliqueSubdivisionsChallenge`. The step equality (6) in Theorem B is `first_family_steps`, with `first_clique_step` as a specialization. These theorems use the actual random graph experiments. The proofs in `CliqueSubdivisions` follow Appendices A and B. The [alignment metadata](../lean/palomar/CliqueSubdivisions/formalization.yaml) identifies the hypotheses of each comparison.

## Degree comparison and first occurrence

`core G` is the union of the vertex sets of all induced subgraphs of minimum degree at least two. Its degree tail is `supply G d`. The corresponding tail on all target vertices is `demand H d`. Degree order on a target means that $i\mapsto\deg_H(i)$ is antitone. Any simple target can be labelled in that order.

A `Route` is an injective sequence from step zero to its positive length, with adjacent consecutive vertices and length at most $L$. Its values beyond that length play no role. A `Model` supplies a route for each ordered adjacent pair, with interiors clear of roots and disjoint for different unordered edges. Selecting either orientation of each edge gives a subdivision. Conversely one can use a representing path and its reverse for the two orders.

A `Router` has roots of sufficient capacity in order of rank and a family of arms at each root. The roots have no arm labels. Each pair of arms at distinct roots admits a route whose interior uses only those arm labels. This guarantees disjoint interiors when the incident edges at each target vertex use different arms. The random construction in Lemma 8 gives this labelling by the disjoint trees and by choosing a label from either side for each connector.

`necessary` proves the forward implication of (3) without a labelling. `degree_test` assigns distinct arms to the incident edges of each target vertex. The example of the octahedral graph in the [finite checks](../checks/exact.py) explains the need for a routing hypothesis in a deterministic converse.

An `Ordering n` is a permutation of all possible edges represented by a finite index set. The law `uniformOrder` assigns the same mass to each permutation. `reveal π m` contains the first $m$ edges and is constant once the list is exhausted. `arrives` uses the edge count, so the zero-based position $i$ corresponds to step $i+1$. The events `hubs` and `occurs` test the degree supply and the existence of a subdivision, respectively. The latter permits any finite length bound. The simultaneous formula quantifies over any finite type indexing targets, including repeated graphs and targets whose labels are in arbitrary order.

## Distribution in the clique window

For any fixed $D\ge4$ and positive time, [Forest](../lean/CliqueSubdivisions/Forest.lean) proves the size and surplus concentration `PositiveProfiles`. In Appendix A the parameter $z$ solves $np/(1-p)=z/(1-e^{-z})$. This uses edge odds. It has $nz^D\to(2t)^D$ in the clique window and $nz^3/\log n\to\infty$. The profile estimate in the full range of (2) uses [the young giant theorem](https://arxiv.org/abs/0906.1839) in the manuscript.

[CoreLaw](../lean/CliqueSubdivisions/CoreLaw.lean) proves uniformity by replacing the internal edges at fixed core set and edge count. The internal count in Lemma 2 is $s+u/2$, so the number of ordered adjacent pairs is $2s+u$. The surplus list $x$ has weight proportional to $\prod_i 2/(x_i+2)!$ before conditioning on simplicity. The coefficient `weight s R u` uses surplus values from zero to $R+1$. It gives $Z(s,u)$ once the cutoff covers $u$. The [simplicity comparison](../lean/CliqueSubdivisions/Simplicity.lean) bounds the change in the histogram law by designating a pair of half-edges at each vertex and bounding the extra defects.

The histogram has one coordinate for each exact degree $i+4$, with $i$ starting at zero. Its product law is supported on sequences of finite support. [Histogram](../lean/CliqueSubdivisions/Histogram.lean) gives the estimates at deterministic profiles and their transfer to random profiles. [Marginal](../lean/CliqueSubdivisions/Marginal.lean) transfers positive-time estimates to uniform prefixes and arbitrary sequences of edge probabilities by binomial concentration and monotonicity.

[Arms](../lean/CliqueSubdivisions/Arms.lean) supplies the router on the event that enough degree-$D$ roots exist, with vanishing failure probability. It uses the finite estimate in Lemma 16 and the absence of higher degrees with high probability. [Pivot](../lean/CliqueSubdivisions/Pivot.lean) bounds the conditional first moment on search failure by symmetry among terminals in the branch pairing. This gives equality at the actual first step. These arguments do not require an estimate for short paths.

## Transfer statements

The proof of the main theorem uses the full histogram. The transfer statements below use moments or joint count laws.

* For a general experiment `restricted_tail` uses limits of restricted binomial moments including the moment of order zero. `clique_limit` combines these with the probability of a routing certificate. The bound for prescribed high coordinates in (17) uses `restriction_bound` and `weighted_moment` for the coefficient law.
* The positive-time joint count law under common labels transfers to a uniform edge ordering. `joint_hit_limit` uses this law and bounds on exceptional events at the first sufficient count. The proof of the joint law by marking vertices, convergence of paths in the Skorokhod topology and the gamma representation are in the manuscript.
* For growing families, `family_window` uses the last-edge identity and an upper bound on the second moment of the pivotal count. `family_limit` takes coverage, failure estimates and length functions as hypotheses. `growing_limit` transfers a given count limit. Lemma 13 on uniform subsets is proved in Lean. The short path estimates, the evaluation of the pivotal second moment, the long-window estimates and the evaluation of the normal limit in (7) are in the manuscript.

## Statements

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 2 | `core_replacement` | Replacement of the edges internal to the core preserves its vertex set when the replacement has minimum degree two. |
| Lemma 2 | `uniform_core` | Each eligible internal graph has the same extension count at fixed core set, host size and internal edge count. |
| Proposition 9 | `necessary` | The union of representing paths witnesses all the required degree inequalities. |
| Proposition 9, Theorem A | `degree_test` | A labelling of disjoint arms with short connections suffices for every eligible target ordered by degree. |
| Main theorem, Theorem A | `clique_test` | For a clique the tail at its maximum degree decides the test under the routing hypothesis. |
| Theorem B | `first_target` | Lower degree supply and routing at the first sufficient count imply first occurrence at that step. |
| Theorem B | `first_clique` | For cliques it suffices to have the routing certificate at the first sufficient count. |
| Lemma 2, equation (11) | `weight_ratio` | Swapping zero and one at a coordinate bounds the ratio of consecutive coefficients. |
| Lemma 2, equation (12) | `weight_iteration` | Iterating the ratio bound controls a decrease by any feasible surplus. |
| Lemma 11, equation (17) | `restriction_bound` | A common lower bound on specified surplus coordinates restricts their total weight. |
| Lemma 11, equation (17) | `weighted_moment` | Summing over coordinate sets bounds the unnormalized binomial moment of the tail. |
| Lemma 11, moment inversion | `moment_error` | Truncated inclusion and exclusion with the first omitted term as error. |
| Lemma 11, marginal inversion | `restricted_tail` | Limits of binomial moments on a high-probability event give the Poisson upper tail. |
| Main theorem, marginal consequence of Lemma 11 | `clique_limit` | For arbitrary finite experiments use restricted moment limits and high-probability routing. |
| Theorem B, last-edge identity | `reverse_sum` | Sum the weight of a first success by counting deletions that destroy success. |
| Theorem B, equation (20) | `reverse_bound` | Cauchy–Schwarz gives the bound for failure on a good profile at a first step. |
| Main theorem, edge count mixture | `random_prefix` | The independent-edge experiment is a mixture of uniform prefixes. |
| Lemma 11, transfer to fixed edge counts | `clock_concentration` | The rescaled edge count has vanishing mean square error at positive times. |
| Lemma 11 | `joint_count_limit` | Transfer a continuous positive-time joint count law under common labels to uniform edge order. |
| Lemma 11 | `count_limit` | The count threshold has the stated distribution under restricted binomial moment convergence. |
| Theorem B | `first_success` | Profile control and moment convergence give coincidence of first steps with a length bound. |
| Theorem B | `joint_hit_limit` | Transfer a joint count distribution to first occurrences for a fixed family under the marginal and profile assumptions. |
| Theorem B | `clique_hit_limit` | The marginal hypotheses give the clique hitting distribution. |
| Main theorem, equation (1) | `fixed_edge_limit` | Evaluate the hitting law at a deterministic sequence of edge counts under the hypotheses of Theorem B. |
| Lemma 12 and Theorem B | `profile_control` | Uniform second moment and failure bounds on a good event imply a vanishing sum of reverse-step errors. |
| Main theorem, infinite endpoints | `fixed_edge_endpoints` | Take the rescaled fixed edge count to either infinity under the same moment and profile assumptions. |
| Main theorem, independent edges | `independent_edge_limit` | Mix the deterministic count law and use concentration of the random edge count. |
| Main theorem, independent edges | `independent_edge_endpoints` | Monotonicity gives the limits at infinity for independent edge probabilities. |
| Theorem C | `family_window` | A finite window bounds the simultaneous failure probability using the number of demands, the length of the window and the pivotal and routing estimates. |
| Theorem C | `family_limit` | Coverage with vanishing error gives simultaneous equal first steps, separation and the prescribed path bounds. |
| Theorem C, equation (7) | `growing_limit` | At a deterministic step transfer a given tail limit to occurrence for a sequence of growing targets. |
| Lemma 13 | `slice_variance` | For a monotone function with increments at most one, the last mean increment times the prefix size bounds the variance. |
| Lemma 3 | `conditioned_histogram` | A rejection estimate bounds the distance between the coefficient histogram and an independent Poisson vector. |
| Corollary 4 | `rare_histogram` | The omitted category absorbs the trial count constraint. |
| Lemma 5 | `poisson_affinity` | Product affinity and the square-root estimate for total variation. |
| Proposition 6 | `rate_comparison` | Relative errors in the base mean and tilt give a squared root-mean error bound uniform in the cutoff. |
| Proposition 6 | `histogram_profile` | The finite profile estimate combines the rejection and rate errors with explicit constants. |
| Proposition 6 | `histogram_limit` | The distance in the finite comparison tends to zero along any cutoffs with the stated error conditions. |
| Proposition 6 | `full_poisson` | A summable mean sequence gives a probability law with the required finite projections. |
| Proposition 6 | `histogram_cutoff` | The whole coefficient histogram is independent of the cutoff once it covers the surplus. |
| Proposition 6 | `full_histogram` | At deterministic size and surplus in the stated range the full sequence has a Poisson product approximation in total variation. |
| Proposition 6, Theorem A | `histogram_mixture` | Tight profile errors and vanishing average conditional error give the same approximation in a finite mixture. |
| Proposition 6, Theorem A | `core_histogram_limit` | Tight size and surplus and an aggregate error from simplicity give the full Poisson comparison for the graph. |
| Main theorem | `supply_from_histogram` | The mean above degree D vanishes, so the degree-D count determines the limit under the histogram comparison. |
| Main theorem | `positive_count_limit` | Profiles and simplicity at fixed positive times give the explicit Poisson upper tail for the independent-edge core. |
| Main theorem | `positive_clique_limit` | The positive-time estimates and routing imply the threshold distribution at fixed positive parameters. |
| Main theorem, fixed edge counts | `fixed_marginal` | Compare a deterministic step with neighbouring independent graphs. The result holds at all finite and infinite arguments. |
| Main theorem, independent edges | `independent_marginal` | Positive-time estimates, routing and monotonicity give all finite and infinite arguments. |
| Lemma 2 | `simplicity_bound` | The distance between graph and coefficient histograms is at most the average simplicity loss at the random core size and surplus. |
| Lemma 2, Proposition 6 | `simplicity_of_tightness` | Tight core size and surplus imply vanishing error from simplicity. |
| Lemma 2, main theorem | `positive_simplicity` | For the independent graph at positive times, the profile estimate implies the simplicity comparison. |
| Main theorem, fixed edge counts | `fixed_threshold` | The independent profile and routing estimates imply the fixed-count limits at all parameters. |
| Main theorem, independent edges | `independent_threshold` | The independent profile and routing estimates suffice for the independent-edge limits at all parameters. |
| Appendix B, Lemma 16 | `arm_bound` | The finite search bound uses a factor of 2^24 in the statement. The proof gives 2^14. The public conclusion only asks for some length bound. |
| Appendix B, Lemma 16 | `positive_routing` | At each positive time, profile concentration implies a vanishing error for routing from the available high-degree sites. |
| Main theorem | `fixed_clique_threshold` | Tight size and surplus at positive times suffice for the fixed-size result at every rescaled argument. |
| Main theorem | `independent_clique_threshold` | Tight size and surplus at positive times suffice for the independent-edge result at every rescaled argument. |
| Appendix A, Lemma 15 | `core_concentration` | Using edge odds and a surplus scale growing faster than log n, the core size and surplus are tight on their fluctuation scales. |
| Appendix A, Lemma 15 | `unconditional_profiles` | At positive rescaled times with fixed D at least four, the profile estimates follow from the independent-edge law. |
| Main theorem | `fixed_clique_limit` | At arbitrary integer edge counts with converging rescaled times, including the infinite endpoints, the actual probability of a clique subdivision has the stated limit. |
| Main theorem | `independent_clique_limit` | The law for independent edges holds throughout the window and at both infinite endpoints. |
| Theorem B, Appendix B | `first_family_steps` | Simultaneous equality of the first subdivision step and the first sufficient count for any fixed finite family with minimum degree at least two and maximum degree at least four. |
| Theorem B, clique case, Appendix B | `first_clique_step` | The first clique subdivision of order D+1 occurs when the core first has D+1 vertices of degree at least D, with probability tending to one. |
