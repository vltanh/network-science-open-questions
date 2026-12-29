# Statement correspondence

The [main paper](paper.pdf) ([source](paper.tex)) treats the fixed-edge graph. Section references in the companion tables refer to [Peeling, prediction and extensions of the colouring window](extensions.pdf) ([source](extensions.tex)). The [Challenge](../lean/palomar/SparseColours/Challenge.lean) and [Solution](../lean/palomar/SparseColours/Solution.lean) use `SparseColoursChallenge`. The [comparator](../lean/palomar/SparseColours/comparator.json) names the statements and the [metadata](../lean/palomar/SparseColours/formalization.yaml) gives their source locations. Only the challenge uses statement placeholders.

## Theorems in the main paper

[ArticleDefs.lean](../lean/SparseColours/ArticleDefs.lean) gives each numbered statement as a proposition with named fields. [Article.lean](../lean/SparseColours/Article.lean) proves the propositions. The [statement index](../lean/palomar/SparseColours/formalization.yaml) maps the individual estimates to the proofs.

| Paper | Comparator target | Interpretation |
| --- | --- | --- |
| Theorem 1 | `chromatic_law` | Chromatic number at a limiting edge density in the uniform simple model. |
| Theorem 2 | `crossing_window` | Uniform width, variance, point masses and tails at bounded linear budgets. |
| Theorem 3 | `defect_curve` | Budget dependence, finite mean estimate and tests at and off the critical density. |
| Theorem 4 | `occupation_estimates` | Active fraction integrated over the level of the last successful prefix. |
| Theorem 5 | `leaf_comparison` | Effect of one insertion on the laws of statistics invariant under leaf insertion. |

[Fresh.lean](../lean/SparseColours/Fresh.lean) defines a word of oriented pairs with distinct unordered keys. Each size-$m$ graph gives $m!2^m$ such words. The total of the feasible indicators counts successful prefixes starting at the empty graph, giving the first failure index or $\binom n2+1$ on exhaustion. The jump of the distribution function from $m$ to $m+1$ is the mass at $m+1$. The quantile in [Quantiles.lean](../lean/SparseColours/Quantiles.lean) uses the first weak crossing.

[CriticalDefs.lean](../lean/SparseColours/CriticalDefs.lean) defines the density by a limsup. The convergence proof splits the vertex set, allocates independent draws to the parts and iterates the balanced comparison in [Tiling.lean](../lean/SparseColours/Tiling.lean). [PaletteLimit.lean](../lean/SparseColours/PaletteLimit.lean) gives quantitative separation. [OddLimit.lean](../lean/SparseColours/OddLimit.lean) treats the lower boundary for three colours. [ChromaticDefs.lean](../lean/SparseColours/ChromaticDefs.lean) tests existence of a $q$-colouring and failure of a $(q-1)$-colouring at a fixed size. All sequences with a finite limiting density have admissible sizes eventually.

[StoppedDefs.lean](../lean/SparseColours/StoppedDefs.lean) stops the independent word just before its first infeasible insertion. [Stopped.lean](../lean/SparseColours/Stopped.lean) identifies the mean stopped weight with the mean successful increments plus its initial value. The summand in [RestartDefs.lean](../lean/SparseColours/RestartDefs.lean) is the conditional probability of crossing on the next draw times the mean feasible prefix count in an independent continuation. The empty continuation is feasible, so the count includes the new failing edge in the lifetime. [Continuation.lean](../lean/SparseColours/Continuation.lean) proves that survival probabilities tend to zero and the diagonal limit equals the supremum of the finite sums.

[StatisticDefs.lean](../lean/SparseColours/StatisticDefs.lean) tests invariance when the first endpoint is isolated. The Hellinger sum has no factor $1/2$. [LocalLower.lean](../lean/SparseColours/LocalLower.lean) uses the crossing test on a word with a fresh edge, restricting to simple outcomes. Its expectation is the simple jump times the probability of simplicity at the larger size. [RelativeMass.lean](../lean/SparseColours/RelativeMass.lean) bounds the squared jump by a constant times the smaller adjoining probability divided by $n$.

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
* [`cores.py`](../checks/cores.py) compares the core histogram recursions and conditional probabilities with exhaustive enumeration. It tests cost retention for all subinstances in small examples and verifies the rank laws.
* [`clock.py`](../checks/clock.py) propagates every edge deletion order with multiplicity, groups by active counts and stopping steps, and compares the resulting full crossing law and mixed rising moments with the finite kernel.
* [`prediction.py`](../checks/prediction.py) verifies the moment support factorization for vertex and overlapping edge weights, the projection identities at rational edge probabilities, the list condition for extending a palette, and the inclusion and exclusion calculation for sampling distinct ranks.
* [`warning_assignments.py`](../checks/warning_assignments.py) checks candidate-end marginals, the entropy change and support conditions for pairs of assignments in small examples. It does not check the large-palette assumptions.
* [`score.py`](../checks/score.py) uses Arb at 128 bits. The manuscript justifies omission of nonpositive log terms and the one-sided mesh and monotonicity estimates for the variance factors. The interval calculations give the numerical inequalities in Sections 11 and 13. For the edge statistic with $t=4/3$ the script bisects the degree interval until the strict inequalities hold on every subinterval.

The [audit](../lean/scripts/Audit.lean) checks dependencies throughout the solution and its library. Allowed axioms are propositional extensionality, quotient soundness and classical choice. The [replay](../checks/replay.py) compares independent exports of the challenge and solution with Lean, Nanoda and verified Con-Ron. The [archive](../submission.zip) contains the Lean sources, pinned manifest, metadata and comparator at the same relative paths as the [project](../lean).
