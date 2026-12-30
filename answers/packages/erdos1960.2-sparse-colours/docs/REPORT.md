# Statement correspondence

The [main paper](paper.pdf) ([source](paper.tex)) treats the fixed-edge graph. Section references in the companion tables refer to [Peeling, prediction and extensions of the colouring window](extensions.pdf) ([source](extensions.tex)). The [Challenge](../lean/palomar/SparseColours/Challenge.lean) and [Solution](../lean/palomar/SparseColours/Solution.lean) use `SparseColoursChallenge`. The [comparator](../lean/palomar/SparseColours/comparator.json) names the statements and the [metadata](../lean/palomar/SparseColours/formalization.yaml) gives their source locations. The Challenge imports only Mathlib. Its definitions precede the statement placeholders. The [source check](../checks/challenge.py) follows the definition imports and compares the blocks in dependency order. It matches the theorem headers against the Solution. The comparator checks the elaborated statements and the proofs.

## Theorems in the main paper

[ArticleDefs.lean](../lean/SparseColours/ArticleDefs.lean) states the main answer as `MainAnswer`. It joins the variance and quantile bounds for simple graphs with the restart bound for independent sampling. All statements in the table refer to the main paper. Target names omit the namespace `SparseColoursChallenge`. The [statement index](../lean/palomar/SparseColours/formalization.yaml) includes individual estimates used in the proofs.

| Paper | Proof | Comparator target | Content |
| --- | --- | --- | --- |
| Main theorem | §2 | `main_answer` | Linear variance and square-root separation of fixed quantiles for simple graphs. Uniform mean restart time for independent draws, averaged over the last feasible state. |
| Theorem A | §3 | `location_law` | Convergence of the mean per vertex, strict sides of the threshold, dependence on the budget, a finite upper bound and quadratic onset of cost. |
| Theorem B | §4 | `budget_slope` | Lower bound on the gain in threshold from increasing the budget, a first-moment upper bound and the limiting ratio at large budgets. |
| Theorem C | §5 | `chord_limit` | Every chord ending at a large budget has slope close to the number of colours, uniformly in its starting point. |
| Theorem D | §6 | `local_law` | Gaussian lower bounds for point probabilities and both tails near the mean, a uniform pointwise upper bound and Gaussian upper bounds on the late side. |
| Theorem E | §7 | `critical_tests` | Necessary and sufficient tests for limiting probabilities, attainable mixtures and a positive lower bound at the rounded threshold. |
| Theorem F | §8 | `chromatic_law` | The chromatic number at a limiting edge density, including the alternatives at a critical density and sequences realising each mixture. |
| Theorem G | §9 | `binomial_shift` | One increasing path and an independent binomial variable approximate the observations of all statistics invariant under leaf insertion, with exponentially small error for bounded tests. |
| Theorem H | §10 | `sharp_differences` | Bounds of every order for forward differences and a matching central lower bound somewhere in the window for each fixed order of the failure probability. |
| Theorem I | §11 | `profile_law` | Subsequence existence, entire extension of each limit, locally uniform convergence of all scaled differences and derivative bounds. |
| Theorem J | §12 | `joint_shift` | A common independent binomial delay for a vector of crossing times, and the parity test against every bounded function of their signed differences. |
| Theorem K | §13 | `shift_obstruction` | An early clique gives a matching lower bound on the error for every independent binomial delay of linear size with a nonnegative starting vector. |
| Theorem L | §14 | `early_law` | Gaussian upper bounds on the early side for positive budget density and the converse criterion for a linear interval about the mean. |
| Theorem M | §15 | `sparse_deviation` | Upper and lower estimates for early failure and the logarithmic rate at small positive densities for growing sublinear budgets, including the change of regime for three colours. |
| Theorem N | §16 | `fixed_budget` | A finite polynomial for the leading probability at fixed budget, uniform error one power of n smaller, and an exception bound for the excess of the core. |
| Theorem O | §17 | `fixed_core` | Conditional core law and deterministic equality cases. The exponent and clique structure are explicit for proper colouring or three colours. |
| Theorem O | §17 | `clique_coefficient` | Evaluation of the leading polynomial for proper colouring or three colours, by counting partitions and oriented edge orders. |
| Theorem P | §18 | `sampling_law` | Comparison of mixed prefixes and simple graphs. Bounds for the supremum and sum of distribution differences and the displacement of fixed quantiles. |
| Theorem Q | §19 | `sampling_mean` | Convergence of the survival series, signed bounds for the mean displacement and its limit at sublinear budgets. |
| Theorem R | §20 | `repeat_correction` | First-order correction to the distribution function for proper colouring in terms of the simple crossing mass. |
| Theorem R | §20 | `repeat_correction_lower` | Matching lower bound on the gap throughout the central window for proper colouring. |
| Proposition 1 | §2 | `occupation_estimates` | Increasing weights, occupation moments and bounds for the independent process. |
| Proposition 2 | §2 | `leaf_comparison` | Mean sensitivity and Hellinger bounds under leaf insertion. |
| Lemma 3 | §15 | `surplus_witness` | Disjoint induced subgraphs carrying the cost, with an excess bound from a connected maximum cut inequality. |
| Proposition 4 | §18 | `repeat_count` | Identity for the expected number of prefix edges whose repetition causes failure, counting each prefix position once. |
| Proposition 4 | §18 | `repeat_step` | Bound on this quantity by a multiple of the probability of attaining the budget. |

### Finite probability spaces

A vertex type `V` has a `Fintype` instance. The limit statements use `Fin n`. The instance `NeZero q` lets the library take a minimum over colourings. For fixed $q\ge3$ it follows from the palette bound. Integer bounds $R$ on $r/n$ suffice by rounding any real upper bound up to the next integer. Averages over independent ordered pairs require at least two vertices. A simple prefix of length $m$ exists for $m\le\binom n2$. At bounded edge density this holds eventually.

[Fresh.lean](../lean/SparseColours/Fresh.lean) defines a word of oriented pairs with distinct unordered keys. Each size-$m$ graph gives $m!2^m$ such words. The total of the feasible indicators counts successful prefixes starting at the empty graph, giving the first failure index or $\binom n2+1$ on exhaustion. The jump of the distribution function from $m$ to $m+1$ is the mass at $m+1$. The quantile in [Quantiles.lean](../lean/SparseColours/Quantiles.lean) uses the first weak crossing.

[CriticalDefs.lean](../lean/SparseColours/CriticalDefs.lean) defines the density by a limsup. The convergence proof splits the vertex set, allocates independent draws to the parts and iterates the balanced comparison in [Tiling.lean](../lean/SparseColours/Tiling.lean). [PaletteLimit.lean](../lean/SparseColours/PaletteLimit.lean) gives quantitative separation. [OddLimit.lean](../lean/SparseColours/OddLimit.lean) treats the lower boundary for three colours. [ChromaticDefs.lean](../lean/SparseColours/ChromaticDefs.lean) tests existence of a $q$-colouring and failure of a $(q-1)$-colouring at a fixed size. All sequences with a finite limiting density have admissible sizes eventually.

[StoppedDefs.lean](../lean/SparseColours/StoppedDefs.lean) stops the independent word just before its first infeasible insertion. [Stopped.lean](../lean/SparseColours/Stopped.lean) identifies the mean stopped weight with the mean successful increments plus its initial value. The summand in [RestartDefs.lean](../lean/SparseColours/RestartDefs.lean) is the conditional probability of crossing on the next draw times the mean feasible prefix count in an independent continuation. The empty continuation is feasible, so the count includes the new failing edge in the lifetime. [Continuation.lean](../lean/SparseColours/Continuation.lean) proves that survival probabilities tend to zero and the diagonal limit equals the supremum of the finite sums.

[StatisticDefs.lean](../lean/SparseColours/StatisticDefs.lean) tests invariance when the first endpoint is isolated. The Hellinger sum has no factor $1/2$. [CrossMark.lean](../lean/SparseColours/CrossMark.lean) proves that the expectation of the crossing test restricted to simple outcomes equals the simple jump times the probability of simplicity at the larger size. [LocalLower.lean](../lean/SparseColours/LocalLower.lean) uses this identity to bound local crossing probabilities from below. [RelativeMass.lean](../lean/SparseColours/RelativeMass.lean) bounds the squared jump by a constant times $\min(P_{m+1},1-P_m)/n$.

### Shifts and profile limits

[ShiftDefs.lean](../lean/SparseColours/ShiftDefs.lean) encodes independence by nested averages. The path depends on a simple word and a first string of coins. A separate string supplies the binomial shift. Outside the interval of observation all coordinates are set to the statistic at the empty graph. [VectorSharpDefs.lean](../lean/SparseColours/VectorSharpDefs.lean) tests a translated vector against all bounded functions. The lower bound uses the earliest proper crossing for the smallest palette.

[ProfileDefs.lean](../lean/SparseColours/ProfileDefs.lean) uses the natural floor, which clips negative indices to zero. `meshProfile` is the forward difference scaled by the appropriate power of $\sqrt n$. The complex extension is an analytic function on the whole plane agreeing with the limiting distribution on the real line. The assertion about derivatives assumes convergence along the chosen sequence. Existence of a convergent subsequence is a separate conclusion.

### Rare failure and repeated draws

[DeviationDefs.lean](../lean/SparseColours/DeviationDefs.lean) uses $u=r+1$ for the number of errors forced on failure. [FixedDefs.lean](../lean/SparseColours/FixedDefs.lean) defines the core by taking the union of the vertex sets of minimum induced degree at least $q$. Its excess is edges minus vertices. Witnesses use all their labels. `patterns` counts oriented words with distinct unordered edges, so a witness with $t$ edges has $2^t t!$ representations on its labels. [FixedCliqueDefs.lean](../lean/SparseColours/FixedCliqueDefs.lean) requires a partition into complete blocks and counts all induced edges to exclude any additional edges between blocks. The conditional estimate includes positivity of the failure probability.

[SamplingDefs.lean](../lean/SparseColours/SamplingDefs.lean) uses a simple prefix followed by independent draws. It counts a repeated edge once per occurrence in the objective. The mean under independent sampling is a sum of survival probabilities, with summability in the range of the mean estimate. In [RepeatStep.lean](../lean/SparseColours/RepeatStep.lean) the sum over both orientations of each used pair is twice the sum over prefix positions. The identity in `repeat_count` uses the latter sum, and `repeat_step` bounds the resulting expression in survival probabilities. The correction for proper colouring uses the jump from $m$ to $m+1$.

Historical claims, interpretations and open questions are outside the Lean statements. The main theorem and its extensions use the discrete proofs in the paper. Their arguments do not require a threshold formula, a limiting profile as input or the probabilistic assumptions of the companion.

## Finite ingredients and the companion paper

[Definitions](../lean/SparseColours/Definitions.lean) uses normalized finite averages. `draws` is the independent uniform occurrence process. `loss` sums the differences of the full and censored observables at the successive prefixes, multiplying each by feasibility at the terminal prefix. In [Setup](../lean/SparseColours/Setup.lean), `Pair V` is the set of ordered pairs of distinct vertices. The two orientations have identical cost, so this gives uniform unordered edges with replacement. Graphs are multisets. `opt` is the minimum number of monochromatic occurrences, `fatal` records a strict increase in `opt`, and `fraction` is the proportion of vertices incident to a possible fatal pair. The function `stage q r` is zero below budget $r$, the active fraction at $r$ and one above. Multiplication by `feasible q r` gives `activity q r`. The finite path `history` includes the starting multiset.

| Comparator target | Interpretation |
| --- | --- |
| [`star_deletion`](../lean/SparseColours/Deletion.lean) | Section 15, censored arrivals, for an arbitrary finite incidence matrix with uniform row and column averages $\rho$. The multiplier is $(1+\rho)^T-1$. The fixed initial state is common to the histories. Only subsequent arrivals are censored. |
| [`graph_deletion`](../lean/SparseColours/Graph.lean) | Instantiates the inequality with the stage and feasibility weight at $\rho=2/n$. |
| `charged_bound` | The probability that the test causes failure at level $r$ is at most the square of the active fraction there. |
| `test_duration` | For arbitrary states and nonnegative weights, bound the mean square of the weighted fatal indicators of a common independent test by the square of the weighted active fractions. |
| [`hit_variance`](../lean/SparseColours/Hitting.lean) | For $T=n+1$ draws in the Lean statement, $\operatorname{Var} L_T\le T\mathbb E A_{T-1}^2$ as in Section 15. Here $n$ in the Lean argument is a horizon index. The vertex count is `Fintype.card V`. |
| [`identify_fails`](../lean/SparseColours/Locks.lean) | In ordinary colouring with $q\ge3$, activity of $u$ rules out feasibility at the current optimum after deleting its star and requiring all its neighbours to be assigned a common colour. |
| `class_after_incident` | If the minimum cost is unchanged by an added edge $ab$, then $v$ agrees with $a$ in all new minimisers exactly when every former minimiser gave $a$ the colour of $b$ or $v$. |
| `class_common` | For a root $u$, alternatives of this kind at both $a,b$ imply agreement of $u,v$ after insertion at unchanged minimum cost. |
| [`weighted_wedges`](../lean/SparseColours/Wedges.lean) | Section 15's common-neighbour comparison for arbitrary symmetric relations with nonnegative nonincreasing weights $w$ for which $t w(t)$ is nondecreasing. |

The companion uses a continuous-time argument with incidence labels and general arity. Its Poisson clock, higher-arity resampling and warning analysis use the written proof. The uniform moment estimates for ordinary graphs use the discrete proof in the main paper.

### Cores, ranks and clocks

The [pruning definitions](../lean/SparseColours/PeelDefs.lean) delete stars along a given list of vertices. Positions in [`rankSets`](../lean/SparseColours/Setup.lean) run from $0$ through $M-1$. The actual ranks used for the crossing run from $1$ through $M$.

| Comparator target | Interpretation |
| --- | --- |
| [`retain_cost`](../lean/SparseColours/Peeling.lean) | If `vs` can be peeled from $x$ by vertices of current degree below $q$, the optimum in every submultiset $y$ equals the optimum on every $z$ between its pruned edges and $y$. |
| [`rank_sets`](../lean/SparseColours/Ranks.lean) | The number of position subsets with $\ell$ chosen below $m$, $m$ chosen and $r$ chosen above $m$ is $\binom m\ell\binom{M-m-1}r$. |
| [`rank_mass`](../lean/SparseColours/Order.lean) | Summing the counts gives $\binom M{\ell+r+1}$. |
| `rank_first` and `rank_second` | Sum the counts with weights $m+1$ and $(m+1)(m+2)$. Normalizing gives the conditional moments in Sections 8 and 15. |
| [`rank_cross`](../lean/SparseColours/Cross.lean) | The mixed rising moment for retained ranks $\ell+1$ and $\ell+k+2$ with $r$ positions still above. |
| [`clock_moments`](../lean/SparseColours/Clock.lean) | Given first and mixed spacing-transform equalities on a uniform finite space, derive the conditional mean and covariance formulas of Section 9. The vector entries `X` and `Y` are the ordered ranks. The path lengths are `u` and `v` with `v ≤ u`. |
| [`chain_moments`](../lean/SparseColours/Chain.lean) | The full joint rising-moment identity of Section 15. A [path](../lean/SparseColours/Paths.lean) lists $(a_r,k_r)$, the decreasing active counts and arbitrary nonnegative marks. `chainMoment` directly uses the transition probability $\binom m{a_r-1}/\binom h{a_r}$ to $m$ remaining positions. The theorem evaluates this recursion by a product, including normalization at all marks zero. |

The conditional uniformity of the rank kernel, memoryless clock representation, core profile limit, conditional local normal law, its error estimates and the smaller-graph histogram test use the manuscript. The chain recursion is an explicit finite probability calculation. The separate argument by spacing transforms uses the transform equalities as hypotheses.

### Limits and prediction

The [kernel definitions](../lean/SparseColours/WindowDefs.lean) specify a positive strictly increasing continuous symmetric distribution function with left limit zero and a global Lipschitz bound. `mix` averages translates over a uniform finite space. In Section 15 the application is to $F=\Phi_{v_j}$, $Z_n=(T-\mu_{n,q})/\sqrt n$ and $x_n=(m-\mu_{n,q})/\sqrt n$. Uniformity applies to the finite space of graph orders. The local approximation, the Gaussian properties and the second-moment estimate are external inputs to the Lean implications.

| Comparator target | Interpretation |
| --- | --- |
| [`extreme_tests`](../lean/SparseColours/Tests.lean) | Under the stated approximation to `mix` and a uniform second-moment bound on $Z_n$, convergence of the probability to zero or one is equivalent to escape of $x_n$ to the corresponding end. |
| `interior_test` | For a comparison sequence $y_n$ where the mixture tends to $u\in(0,1)$, the probability tends to $u$ exactly when $x_n-y_n\to0$. |
| `quantile_gap` | For distinct ordered interior limits the normalized distance is eventually bounded above and bounded away from zero. The explicit Gaussian quantile constant uses the manuscript. |
| [`low_moment`](../lean/SparseColours/Motifs.lean) | A product of degree weights supported below $q$ permits deletion of all marked vertices in the feasibility factor, allowing repetitions and any budget. Section 13 uses this identity to factor mixed moments. |
| `block_moment` | A product of weights supported on peeling orders permits deletion of the entire concatenated list in the feasibility factor. For the edge statistic in Section 13, list the endpoint of smaller degree first, breaking ties by label. Use zero weight on pairs outside the support, including absent edges. The order can include overlapping blocks and repeated endpoints. |
| `lift_motif` | A proper internal colouring can be permuted to extend a proper exterior colouring under the attachment conditions of Section 14. Each internal class forbids at most one exterior colour and no colour is forbidden to every class. |
| [`sign_bound`](../lean/SparseColours/Predict.lean) | On a finite weighted space with an orthonormal family, if $Y-P$ is its tail above weighted degree $D$, then $D\eta^2$ times the excess of the mass of $YP\le0$ over the mass of $Y^2\le\eta^2$ is at most the weighted sum of squared coefficients. |
| [`arc_density`](../lean/SparseColours/Arcs.lean) | Section 12's deterministic edge bound for a changed set $X$ with marked set $B$. The hypotheses give outgoing occurrences with a continuation on a different occurrence after a shared edge, multiplicity at most two and at least $R+1$ at marked vertices. The conclusion is $2\lvert X\rvert+(R-1)\lvert B\rvert\le2\lvert S\rvert$ for $R\ge1$. |

The limits for the vertex and edge statistics and the tree counts use the manuscript. The finite sign estimate supplies the orthogonal truncation step. The Gaussian representation and existence of a finite set of predictors require the probabilistic argument. Section 12's cost asymptotic is conditional on the fixed-point, enumeration, overlap and pruning inputs specified there from [Chan](https://hexagonmath.org/abs/2612.04810v1). The support inequality is independent of those inputs. The sparse graph classification and the unconditional cost bounds do not require the warning analysis.

## Reproduction

Use the [commands](../README.md#verification) with assertions enabled. The finite experiments check models and identities at the parameters listed in each script. Their conclusions are separate from the asymptotic proofs.

* [`histories.py`](../checks/histories.py) propagates path counts and moments through multiset histories. It checks deletion, activity, common tests, variance and class behaviour, including examples with signed and unsigned hyperedges.
* [`leaf_crossings.py`](../checks/leaf_crossings.py) computes exact costs from all assignments on small simple graphs. It checks the crossing test across leaf insertion, balances the marked incidence counts and compares the jumps with exact distribution differences.
* [`finite_extensions.py`](../checks/finite_extensions.py) checks the common path shift for marked leaves, the gain estimate for splitting the vertex set and the disjoint witness bound.
* [`core_counts.py`](../checks/core_counts.py) enumerates simple graphs and labelled clique partitions. It tests cost preservation on pruning, the minimum-excess examples, the first moment and the polynomial coefficient.
* [`sampling.py`](../checks/sampling.py) groups words by multiplicity and checks identities for simple prefixes followed by independent draws.
* [`cores.py`](../checks/cores.py) compares the core histogram recursions and conditional probabilities with exhaustive enumeration. It tests cost retention for all subinstances in small examples and verifies the rank laws.
* [`clock.py`](../checks/clock.py) propagates every edge deletion order with multiplicity, groups by active counts and stopping steps, and compares the resulting full crossing law and mixed rising moments with the finite kernel.
* [`prediction.py`](../checks/prediction.py) verifies the moment support factorization for vertex and overlapping edge weights, the projection identities at rational edge probabilities, the list condition for extending a palette, and the inclusion and exclusion calculation for sampling distinct ranks.
* [`warning_assignments.py`](../checks/warning_assignments.py) checks candidate-end marginals, the entropy change and support conditions for pairs of assignments in small examples. It does not check the large-palette assumptions.
* [`score.py`](../checks/score.py) uses Arb at 128 bits. The manuscript justifies omission of nonpositive log terms and the one-sided mesh and monotonicity estimates for the variance factors. The interval calculations give the numerical inequalities in Sections 11 and 13. For the edge statistic with $t=4/3$ the script bisects the degree interval until the strict inequalities hold on every subinterval.

The [audit](../lean/scripts/Audit.lean) checks dependencies throughout the solution and its library. Allowed axioms are propositional extensionality, quotient soundness and classical choice. The [replay](../checks/replay.py) compares independent exports of the challenge and solution with Lean, Nanoda and verified Con-Ron. The [archive](../submission.zip) contains the Lean sources, pinned manifest, metadata and comparator at the same relative paths as the [project](../lean).
