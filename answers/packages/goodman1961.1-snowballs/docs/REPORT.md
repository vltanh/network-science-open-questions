# From interviews to the Lean statements

[Manuscript](paper.pdf) · [Statements](../lean/palomar/SnowballReplay/Challenge.lean) · [Proof entry points](../lean/palomar/SnowballReplay/Solution.lean)

## The design

The finite set `V` gives the population labels. For each label `x`, `g x` is its set of nominations. The predicate `Lists g V k` requires exactly $k$ distinct other people in each row and no outside names. `Closed g V` requires just the latter condition. General results use positive group size $m$, positive detection radius $s$ and interview horizon $h\ge s$. The target condition is the equality of the reached set from each group member with that group. Setting $h=s$ and $m=s+k$ gives the design in [Goodman, pp. 160–161](https://doi.org/10.1214/aoms/1177705148).

`reach` starts with the seed set at time zero. Each step adds all nominations from the current set. Interviewed people in the last stage have known outgoing rows. Names on the boundary can occur without their own rows becoming available. Changing every unobserved row leaves both the detected and the replayed sets invariant. Distinct targets are disjoint by the defining equality, and an initial member reveals the entire target.

## Correspondence

The comparator targets have namespace `SnowballReplayChallenge`. The proofs live under [SnowballReplay](../lean/SnowballReplay).

| Manuscript | Targets | Meaning |
| --- | --- | --- |
| [Theorem 1](paper.pdf#page=3) | `observable`, `erasure`, `joint` | Deleting all observed group seeds at once gives exactly the targetwise erasure test. For each outside seed set, the joint expectation of any function of $Z,H,Y$ is a product-binomial average. Indicator functions recover each probability. |
| [Equations (1) and (2)](paper.pdf#page=4) | `baseline`, `exact_variance`, `expected_missed`, `goodman`, `strict`, `diagnostics` | The count $H$ is `need`, $Y$ is `both`, and $U$ is `missed`. Explicit finite sums give the means, variances, expected unseeded count and unbiased variance estimates. Positive saving is equivalent to coverage by the set of all nonmembers of some target. |
| [Theorem 3](paper.pdf#page=11) | `no_coverage`, `count_inversion`, `marked_inversion` | At fixed outside count the conditional mean equations determine the zero-coverage function up to its value at zero. For the count experiment `J` is the difference from the candidate. Vanishing of its conditional means through coverage $z$ and its values at $U=0$ forces its values at $U=z$ to vanish. Marked inversion uses all trial counts including zero. |
| [Proposition 6](paper.pdf#page=14) | `same_file`, `same_average`, `project_formula`, `average_gain` | `fibre` enumerates compatible histories inside the observed set. In `project`, the common factor for no seeds outside that set cancels. At a fixed population the interviewed labels determine the final file. The expected conditional variance is written as an expected squared deviation. |
| [Theorem 7](paper.pdf#page=16) | `closure_mean`, `closure_variance` | For $n\ge\max(s,\lvert V\rvert)$ the reached set is closed. Averaging any estimator unbiased on the induced closed populations over the histories with that closure gives the closure estimate. The excess variance is its mean squared discrepancy from that estimate. |

In [Closure.lean](../lean/SnowballReplay/Closure.lean), `f` assigns a real value to each seed set in the fixed population. Restriction to a closed subset uses the same function because an interview rule sees the same lists there. The hypothesis `hu` is unbiasedness on each such subset, including the empty one. The proof keeps ambient seed weights and uses the common factor $(1-p)^{|V|-|J|}$ on a closed subset $J$ in place of the manuscript's odds normalization. Both give the same vanishing residual equations.

## Scope

The population constructions in Theorem 2 and Lemma 4, the reduction from histograms, the span and minimum variance comparisons in Theorem 3, and Corollary 5 use manuscript proofs. The conditional inversion targets assume the mean equations from Lemma 4. The pointwise optimization and finite-horizon obstruction in Theorems 8 and 9, the fixed-size and unequal-probability variants, the normal limit in Proposition 10 and the running-time arguments are outside the Lean statements.

The [predecessor calculation](../../../literature--goodman1961.1--predecessors.json) would require incoming information for probability weighting. The [history averaging method](../../../literature--goodman1961.1--histories.json) motivates conditioning on the final file. The [simplified-data benchmark](../../../literature--goodman1961.1--simplified.json) distinguishes feasible and missing population sizes. The outgoing-list design and replay estimator use the rows actually observed.

The [audit](../lean/scripts/Audit.lean) checks the library and the Solution declarations against `propext`, `Classical.choice` and `Quot.sound`. The finite experiments test examples and implementations separately from kernel verification.
