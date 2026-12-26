# Statement correspondence

The [manuscript](paper.pdf) uses the tracing convention of [Solomonoff and Rapoport (1951), equations (4), (7), (17) and (20)](https://doi.org/10.1007/BF02478357). The [challenge](../lean/palomar/NetAccuracy/Challenge.lean) states the formal results in `NetAccuracyChallenge`. The [solution](../lean/palomar/NetAccuracy/Solution.lean) applies proofs from `NetAccuracy`.

## Discovery order

In [Defs](../lean/NetAccuracy/Defs.lean), $n=N-1$ counts the nonseeds. The uniform permutation of the prescribed list gives degrees `d ∘ σ` in discovery order, including the seed first. For a prefix of length $j$, `budget` gives the total number $A_j$ of lines. A target word of length $M$ suffices since the net has $M$ lines altogether. In `occupied` the seed has label zero. At depth zero `reached` is one. At each next depth it is one plus the number of distinct nonseed labels hit in the budget of the previous count, as in equation (4).

The correspondence with a labelled graph uses deferred exposure. A previously unexamined vertex has a uniform remaining degree label. When its outgoing lines are examined in breadth-first order their destinations are fresh independent uniform vertices, including that vertex itself. Thus the exploration can use one uniform list order and an independent uniform word. The Lean model starts at this ordered exploration. Its statement `word_bridge` proves equality of its mean with the uniform-word mean. The deferred exposure argument from graph paths to the ordered exploration is in Section 2 of the manuscript. [Direct enumeration](../checks/accuracy.py) tests that argument on labelled graphs.

For efficiency of the probability arguments, each draw uses a ticket in `Fin (n * (n + 1))`. If $k$ nonseeds have been seen, tickets below $(n-k)n$ find a new vertex. On deleting one nonseed the threshold is $(n-1-k)(n+1)$ with truncated subtraction. For $n>0$ the corresponding discovery probabilities are $(n-k)/(n+1)$ and $(n-1-k)/n$ in the feasible states. The reduced exploration keeps the full permutation and uses at most $n$ of its entries. This permits the common ticket comparison.

## Formal statements

| Manuscript | Challenge and proof |
| --- | --- |
| Section 1, equations (1) and (2) | [Roots](../lean/NetAccuracy/Roots.lean) proves `root` for $a>1$, `prediction_root` for $a>0$ and `prediction_limit` for scalar fixed points at densities converging to $a>1$. The finite root is in counts. The limit divides those counts by $N$. |
| Equation (4) | [Word](../lean/NetAccuracy/Word.lean) proves `word_bridge` by matching expectations of functions of the count prefix, using the next-draw probabilities. |
| Equation (5) | [Tickets](../lean/NetAccuracy/Tickets.lean) averages over a resampled ticket. [Likelihood](../lean/NetAccuracy/Likelihood.lean) derives the identity weighted by the number of missed targets at a fixed draw. [Deletion](../lean/NetAccuracy/Deletion.lean) sums over possible stopping budgets in `deletion`. |
| Theorem 1 | [Coupling](../lean/NetAccuracy/Coupling.lean) proves `deletion_strict` by a positive-probability ticket pattern. [Budget](../lean/NetAccuracy/Budget.lean) pairs permutations for `budget_bound`. [Bound](../lean/NetAccuracy/Bound.lean) applies Jensen’s inequality for `step_upper` and `step_strict`, then proves `prediction_upper` and `fixed_upper`. Strictness requires positive total and the updated depth to be at least two. |
| Theorem 2, equation (6) | [Collision](../lean/NetAccuracy/Collision.lean) controls the probability of a collision-free prefix. [Birthday](../lean/NetAccuracy/Birthday.lean) proves `birthday` for every depth, with `hubs` counting entries strictly larger than one. No lower degree bound is required. |
| Section 3.1, equations (7)–(9) | [Population](../lean/NetAccuracy/Population.lean) proves `prefix_moment` using the zero sum of centered degrees. [Occupancy](../lean/NetAccuracy/Occupancy.lean) proves `occupancy_moment` by conditioning on the previous count. [Scores](../lean/NetAccuracy/Scores.lean) proves the deterministic stopping and mean estimates `score_one` and `score_mean`. [Lower](../lean/NetAccuracy/Lower.lean) combines these with the no-repeat bound into `positive_lower`, equation (9) multiplied by $N$. Its proof includes saturation by depth $N$. |
| Theorem 2, limits | [Comparison](../lean/NetAccuracy/Comparison.lean) gives finite tests for a sufficient occupancy margin and a scalar upper bound. [Scale](../lean/NetAccuracy/Scale.lean) takes $K=c(B+1)+1$ for fixed $c$ and $R=\lfloor xN\rfloor$. [Limit](../lean/NetAccuracy/Limit.lean) proves `eventually_upper`, `sharp_limit` and `sparse_limit`. |

The limits index $N=i+2$ by $i\in\mathbb N$. The upper bound is eventual strict inequality against each constant above the positive root. The exact positive limit assumes a cap $B$ with $(B+1)^2/N\to0$. The sparse condition is $(H+1)^2/N\to0$ for the number $H$ of degrees above one. The asymptotic theorems concern the expected count at depth $N$, divided by $N$. A directed path can be shortened to a simple one, so this includes every eventually reachable vertex.

## Manuscript results and checks

Sections 4 through 6 and the extensions to independent degrees have mathematical proofs in the draft. They fall outside the comparator declarations. The critical interval uses [the finite transfer theorem](../../solomonoff1951.1-balanced-nets/docs/paper.pdf) to identify the minimizing list, then compares the first large degree with the first repeated target. The first order correction separates early extinction, the overshoot past the available budget and the dependence between a degree prefix and its stopping time.

[Accuracy checks](../checks/accuracy.py) enumerate every assignment and target word for the small examples. They check the exact deletion identity against a reduced word space, including repeated destinations and a degenerate population after deletion. An independent calculation convolves the degree surplus with the geometric waits of equation (12), dropping negative surplus and recording the mass that stops. The exact tests include fixed seed degrees and independent draws of the degrees. The extrema tests compare the full set of allowed lists within the selected finite caps.

For larger populations the geometric computation uses floating point. The population columns give $N\widehat r_N-\mathbb E T$ in vertices. The last column evaluates the leading term of equation (15).

| Degrees | Law | $N=100$ | $N=400$ | Leading term |
| --- | --- | ---: | ---: | ---: |
| Constant two | Prescribed | 0.738262 | 0.733312 | 0.732177 |
| Equal shares of one and two | Prescribed | 3.814851 | 3.456035 | 3.378151 |
| Equal probabilities of one and two | Independent | 4.015343 | 3.629589 | 3.535073 |

The critical-scale check evaluates the probability of encountering a large degree before the first repeat at $N=m^2$ with $m$ large degrees, and the counterpart with independent probability $1/m$. The common limit is $\Phi(1)=\sqrt{\pi/2}\,e^{1/2}\operatorname{erfc}(1/\sqrt2)$.

## Literature and interpretation

[Carayol and Nicaud (2012), Theorem 3](https://doi.org/10.4230/LIPIcs.STACS.2012.194) treats constant alphabet size. A letter is a line and an accessible state is a reached vertex. [Comets, Delarue and Schott (2014), Theorem 2.2(i)](https://arxiv.org/pdf/1309.0624) treat independent emission capacities with a fixed distribution. [Bertacchi et al. (2022), equation (15) and Theorem 5.1](https://arxiv.org/pdf/2110.05950) treat types in fixed proportions.

Section 5.1 compares the examples with [Penrose, arXiv:1409.4371v3, Theorem 4, equation (7)](https://arxiv.org/pdf/1409.4371v3#page=4). The preprint defines survival by the smallest generating-function fixed point on p. 3. For the point mass at one this gives survival one. The estimate for (19) on p. 10 uses a limiting offspring mean above one. The varying-law examples have limiting offspring law concentrated at one despite a common mean above one. The example concerns the multigraph statement in that preprint. The [journal record](https://doi.org/10.1017/jpr.2015.8) supplies publication metadata.
