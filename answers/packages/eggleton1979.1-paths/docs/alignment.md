# The formal switching model

The [manuscript](paper.pdf) studies countably infinite graphs of realizations. The formal statements concern replacements of connected types, indexed by multiplicities. The comparison uses `SwitchPathsChallenge` in the [Challenge](../lean/palomar/SwitchPaths/Challenge.lean) and [Solution](../lean/palomar/SwitchPaths/Solution.lean). The [library](../lean/SwitchPaths) uses `SwitchPaths`. The [route table](paper_routes.tsv) records direct dependencies among the numbered results.

| Paper | Declaration | Content |
| --- | --- | --- |
| Lemma 1 | `alternatives` | Only a batch on one side can change the distinguished counts. |
| Theorem 2 | `coordinates` | Characterize the full neighborhood of a displayed stock. |
| Corollary 3 | `ray` | With a singleton index, adjacency means consecutive natural counts. |
| Lemma 4 | `lower` | Every walk is at least as long as the sum of the directional costs. |
| Lemma 5 | `layer` | Remove a batch fitting the remaining work into one fewer step. |
| Theorem 6 | `schedule` | Construct the walk for nonnegative increments. |
| Theorem 7 | `geodesic` | Meet at the coordinatewise maximum. |
| Theorem 8 | `component` | Reachable states are exactly the displayed stocks. |
| Theorem 9 | `distance` | The cost formula is the minimum over all feasible walk lengths. |

## Quantifiers

A stock assigns each type a natural count or `none` for countable infinity. In `display`, distinguished counts are finite and all other types have infinite multiplicity. A replacement adds the input or output to the same remainder. `Adj` excludes unchanged stocks. `Rules` assumes reversibility, a budget on distinguished copies, persistence of identical pairs, equality of distinguished labels that occur across a replacement, and availability of increments. These are explicit hypotheses of the stock theorems. The numerical distance proof on the coordinate graph has no rule assumptions.

The distinguished index set is finite, including the empty case where there are no moves. The formal model allows any type for the rest and arbitrary natural counts there on each side of a rule. For the graph application the type set is countable and a switch touches only finitely many components.

## Scope outside Lean

The paper constructs the countable collection of connected types, verifies the rules by cutting edges of regular trees and matching endpoints, identifies stocks with isomorphism classes, and proves necessity by forcing finite configurations in each component. The example realizing finite paths uses preservation of tails. These are manuscript arguments. The [tests](../checks/switching.py) use finite local models. The historical evidence for the classification comes from the [1980 publisher abstract](https://doi.org/10.1007/BFb0088904). The abstract does not supply a distance formula.
