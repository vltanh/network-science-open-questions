# The source question and the Lean statements

[Broadbent and Hammersley](https://doi.org/10.1017/S0305004100032680) define distinctness by the bond sequence, with no repeated atom in a self-avoiding walk (p. 631). P1 gives finitely many walk-count types, P2 gives finite outdegrees, and P3 ensures that every source reaches infinitely many atoms and every type (p. 632). Their $\kappa$ is a logarithmic growth rate, so the tested parameter is $r=e^{-\kappa}=1/\mu$. P4 concerns the reversed system and P5 specifies independent bond states (pp. 634–635). The question follows Theorem 7 on p. 641.

In [Example 6](../../../literature--broadbent1957.2--directed-line.json) the bond multiplicity can equal one. The printed extinction statement on p. 635 explicitly takes $p<1$. At one the source has infinitely many wet successors. This is the direct implication of the example at the missing endpoint. For $\mu>1$ the [manuscript](paper.pdf) treats the undirected quasi-transitive case and a reduction for directed systems.

## Scope

The [definitions](../lean/PercolationEndpoint/Defs.lean) belong to both the proof library and the independent [Challenge](../lean/palomar/PercolationEndpoint/Challenge.lean). The [metadata](../lean/palomar/PercolationEndpoint/formalization.yaml) maps the declarations to the manuscript.

| Part | Formal statement |
|:---|:---|
| [Line](../lean/PercolationEndpoint/Line.lean) | A walk from $x$ is an injection on the time indices with start $x$ and unit forward increments. `unique_line` gives existence and uniqueness at every length. `wet_line` and `infinite_line` identify the successors and prove infinitude when every forward bond is open. |
| [Retention](../lean/PercolationEndpoint/Retention.lean) | `reachability` uses the reflexive transitive closure of steps labeled by open bonds. A two-way bond uses one label. `Z e` lists the bonds of the replacements, excluding the centre. Each replacement in the erased configuration survives because every bond it uses has a low mark. `bridge_series` solves the paired generating series identities. |
| [Cycles](../lean/PercolationEndpoint/Cycles.lean) | `disjoint_witnesses` uses the full witness including its centre, indexed by centres on a fixed path. Its overlap bound counts its own index. `retention` converts the number of disjoint witnesses into the discounted power in (1). `interpolation` is Lemma 1. |
| [Growth](../lean/PercolationEndpoint/Growth.lean) | `strict_block` sums a nonnegative submultiplicative sequence given a strict block. `growth_gap` applies this and interpolation to $C_n(a)$. The representation lists the nonbridge counts of the walks at a maximizing root for each length and weight. The same list at any other weight is bounded by the corresponding maximum. The strict block at zero means $r^N C_N(0)<1$. |
| [Weights](../lean/PercolationEndpoint/Weights.lean) | `endpoint_weights` normalizes positive subcritical values on a finite communicating set and supplies a positive minimum. The state space and exit index can be infinite. Subcritical weights converge entry by entry. Only finite partial sums occur in the majorant. |
| [Coins](../lean/PercolationEndpoint/Coins.lean) | `harris` and `harris_family` treat decreasing functions of independent Bernoulli bits, including indicators that exits fail. `cylinder_extinction` combines these inequalities with the weight construction and first-exit bound. |
| [Contraction](../lean/PercolationEndpoint/Contraction.lean) and [Exits](../lean/PercolationEndpoint/Exits.lean) | `first_exit` is Lemma 2. `exit_rate` and `no_infinite_exits` give (5) and force any nonnegative common lower bound on the crossing probabilities to vanish. |
| [Tail](../lean/PercolationEndpoint/Tail.lean) | `recurrent_tail` finds a nonempty set of types that contains the tail and admits no nonempty proper subset closed under the backwards transitions on that tail. |

## From bond events to the hypotheses

For an exit $P$ use $w_P=r^{|P|}$ and subcritical weights $z_j^{|P|}$ along a sequence increasing to $r$. Unused exit indices can have zero weight and the state itself as destination. Concatenation gives the subcritical majorant. A communicating set is chosen from the types seen infinitely often, with exits restricted to endpoints in the set. A separate application uses all types when the internal series are summable and P3 ensures positivity.

In `Cylinders`, a strict lower bound $z$ on the probability of making $k+1$ exits is exceeded by the probability of some finite union of successful paths. This follows by continuity from below, since there are countably many finite paths. Group that finite family by its first exit and take the failure indicator for each group. The finitely many bonds used in the family are independent Bernoulli coins. For any one first exit, the remaining path uses no bond of its prefix, so the group’s success probability is at most the weight of that exit times the probability of making $k$ further exits from the new state. This gives the marginal inequality in the definition.

The interpretation at $p=1$, the graph decompositions, the probabilistic application of the deletion estimate, the classification of bridge components, the branching process and the site coupling are manuscript arguments. The formal series theorem assumes the stated representation, continuity, submultiplicativity and subcritical convergence. The formal extinction theorem takes the finite approximations just described as hypotheses. The Lean scope does not include an infinite product probability space.

## Independent checks

[Exact finite tests](../checks/bridges.py) compare all-source reachability before and after simultaneous deletions on graphs with overlapping witnesses, directed steps, parallel bonds and bridges. They compute path-retention probabilities by summing integer weights for closed, low and high bonds. A separate enumeration groups every simple walk by its first gate, checks the bridge series and compares the probability of successive exits with the failure product and quantitative bound. Truncations of a cubic tree with hanging triangles and of its line graph check the different walk recurrences in the equality and strict cases.
