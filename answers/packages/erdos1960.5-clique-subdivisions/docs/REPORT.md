# Statement correspondence

The [research draft](paper.pdf) gives a threshold distribution for clique subdivisions. The [challenge](../lean/palomar/CliqueSubdivisions/Challenge.lean) states finite graph, counting and conditional limit theorems in the namespace `CliqueSubdivisionsChallenge`. The [solution](../lean/palomar/CliqueSubdivisions/Solution.lean) applies the corresponding proofs from `CliqueSubdivisions`. The [definitions](../lean/CliqueSubdivisions/Defs.lean) use Mathlib's simple graphs on finite labelled vertex sets.

## Degree comparison and first occurrence

`core G` is the union of the vertex sets of all induced subgraphs of minimum degree at least two. Its degree tail is `supply G d`. The corresponding tail on all target vertices is `demand H d`. Degree order on a target means that $i\mapsto\deg_H(i)$ is antitone. Any simple target can be labelled in that order.

A `Route` is an injective sequence from step zero to its positive length, with adjacent consecutive vertices and length at most $L$. Its values beyond that length play no role. A `Model` supplies a route for each ordered adjacent pair, with interiors clear of roots and disjoint for different unordered edges. Selecting either orientation of each edge gives a subdivision. Conversely one can use a representing path and its reverse for the two orders.

A `Router` has roots of sufficient capacity in order of rank and a family of arms at each root. It labels each root by no arm. Each pair of arms at distinct roots admits a route whose interior uses only those arm labels. This guarantees disjoint interiors when the incident edges at each target vertex use different arms. The random construction in Lemma 8 gives this labelling by the disjoint trees and by choosing a label from either side for each connector.

| Manuscript | Lean |
| --- | --- |
| Necessity in Theorem 1 | [Necessity](../lean/CliqueSubdivisions/Necessity.lean) proves `necessary` by taking the union of all route vertices. A root has at least its target degree there, by distinct first steps of incident routes. An interior vertex has distinct neighbours in the two directions. |
| Theorem 1 under a routing certificate | [Routing](../lean/CliqueSubdivisions/Routing.lean) proves `degree_test` by assigning each neighbour a distinct arm. The theorem tests all natural degree cutoffs including zero and one. With minimum degree two, these extra tests repeat the order test. `clique_test` reduces all cutoffs to $k-1$ for $K_k$ with $k\ge3$. |
| First occurrence in Theorem 2 | `first_target` assumes that the lower degree demands hold and a router is available when the count at $D$ first suffices. `first_clique` requires only a router at the first sufficient count. The conclusion is first occurrence with no length restriction on potential earlier witnesses. |

The necessity proof is unconditional. A high-probability claim about existence of routers would require the pairing argument in Section 4. The octahedral graph in the [finite checks](../checks/exact.py) shows why a deterministic converse needs an additional hypothesis.

## Conditional enumeration

[Core](../lean/CliqueSubdivisions/Core.lean) proves `core_replacement` and monotonicity. [CoreLaw](../lean/CliqueSubdivisions/CoreLaw.lean) proves `uniform_core` by a bijection. For a prescribed core vertex set and host edge count, any two internal graphs with equal edge counts and minimum degree at least two there have the same number of extensions with exactly that core. `twice` counts ordered adjacent pairs. Internal edge count $s+u/2$ in Lemma 5 therefore corresponds to $2s+u$ in that count. The permutation factor for half-edges and the estimates for simplicity are in the manuscript.

For surplus vector $x$ the weight is $\prod_i 2/(x_i+2)!$. The coefficient `weight s R u` restricts each surplus to $\{0,\ldots,R+1\}$ and their sum to $u$. Taking $R+1\ge u$ recovers $Z(s,u)$ exactly.

| Manuscript | Lean |
| --- | --- |
| Lemma 5, equation (8) | [Weights](../lean/CliqueSubdivisions/Weights.lean) proves `weight_ratio` with index $v-1$ by swapping zero and one at a coordinate. `weight_iteration` bounds $Z(s,u-j)$ by $(3u/(s-u))^j Z(s,u)$ for $j\le u<s$. |
| Equations (9) and (14) | [Surplus](../lean/CliqueSubdivisions/Surplus.lean) proves `restriction_bound` for a specified set of coordinates subject to a common lower bound $d$ on the surplus. `weighted_moment` sums over sets of size $a$ and bounds the binomial moment before normalization. Use $d=D-2$, divide by $Z(s,u)$ and multiply by $a!$ to obtain the corresponding falling factorial bound. The manuscript applies the simplicity comparison and typical profile estimates. |

## Poisson and hitting-time transfers

[Inversion](../lean/CliqueSubdivisions/Inversion.lean) proves `moment_error` for a finite experiment with nonnegative weights. For $M_i=\mathbb E[\mathbf1_B\binom Xi]$, the approximation to $\Pr(B,X=j)$ by $\sum_{i<r}(-1)^i\binom{j+i}{j}M_{j+i}$ has error at most $\binom{j+r}j M_{j+r}$. [Poisson](../lean/CliqueSubdivisions/Poisson.lean) proves `restricted_tail`. If $M_i\to\lambda^i/i!$ for every fixed $i$, including $i=0$, the restricted upper tail converges to the Poisson upper tail.

[Limit](../lean/CliqueSubdivisions/Limit.lean) proves `clique_limit` for a sequence of arbitrary finite graph experiments. It requires normalized nonnegative weights, the indicated restricted moment convergence for the core count at degree $k-1$, and router probability tending to one. At fixed $k>4$ and $t>0$, use $\lambda=(2t)^{k-1}/(k-1)!$. The event $B$ in Section 5 is the final profile event (13). Equations (14) and (15) with a single observation give the requisite moments, and Lemma 8 gives the routing event. This formal implication uses the univariate route to Corollary 3. The Fourier estimates in Lemma 6, the joint arrival argument, and the squeezing argument at nonpositive times are in the manuscript.

[Pivotal](../lean/CliqueSubdivisions/Pivotal.lean) proves `reverse_sum` and `reverse_bound` for a permutation of a finite ground set. Index the $\binom n2$ possible host edges by that set. A position $m$ in Lean exposes $m+1$ elements. For a monotone property false at the empty set, `atStep` tests its first occurrence. Swapping positions within the exposed set proves the last-edge identity for any weight depending on that set. The second theorem gives its Cauchy–Schwarz bound on a good-profile event with an arbitrary failure predicate. Dividing the sums by the number of permutations gives the probabilistic form in Section 6. Lemma 11 bounds the pivotal second moment by analyzing individual kernel chains in the manuscript.

## Background and scope

[Erdős and Rényi, Section 10](https://static.renyi.hu/~p_erdos/1960-10.pdf) pose the question for $k>4$. For the leading threshold use their Theorem 5e and the precise fixed-margin hypothesis of [Ajtai, Komlós and Szemerédi, p. 294](https://doi.org/10.7282/t3-wpp4-ww63). [Gundert and Wagner, footnote 1](https://arxiv.org/abs/1404.2106) give the historical attribution. [Fountoulakis, Kühn and Osthus, Section 1.2](https://arxiv.org/abs/0705.0325) ask about the likely order of the topological clique near $1/n$. [Im et al., Section 1.4](https://arxiv.org/abs/2207.06653) discuss clique subdivisions at greater densities.

[Ding, Kim, Lubetzky and Peres, Theorem 2](https://arxiv.org/abs/0906.1839) supplies one-sided contiguity for the young giant. Section 2 applies it only to high-probability estimates. Their Corollary 2 concerns uniformly sampled branch vertices. The joint routing of prescribed arms at rare vertices and the first-step analysis require additional arguments. The manuscript is a research claim. Its analytic and random-graph inputs to the formal implications remain outside the Lean development.
