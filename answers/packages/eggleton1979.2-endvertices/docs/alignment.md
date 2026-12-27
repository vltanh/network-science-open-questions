# Scope of the endvertex test

The [manuscript](paper.pdf) uses pairings on a fixed set of ends and rules on multiplicities of connected graphs. The [Challenge](../lean/palomar/SwitchEnds/Challenge.lean) and [Solution](../lean/palomar/SwitchEnds/Solution.lean) use the namespace `SwitchEndsChallenge`. The [proof library](../lean/SwitchEnds) uses `SwitchEnds`. The [route table](paper_routes.tsv) gives the direct dependencies.

| Paper | Declaration | Content |
| --- | --- | --- |
| Lemma 1 | `relabel_switch` | Isomorphisms transport switches. |
| Theorem 2 | `local_reach` | Pairings differing on a finite set communicate. |
| Theorem 3 | `orbit` | Reachability is finite change up to isomorphism. |
| Theorem 4 | `endpoint` | A reachable endvertex has a representative on a finite change of the starting pairing. |
| Theorem 5 | `signature` | A unique neighbor is equivalent to a unique nonzero enabled difference. |
| Theorem 6 | `threshold` | Truncation at two preserves the set of such differences. |
| Theorem 7 | `transport` | Truncation at t + 2k preserves words of length at most k with equal outputs up to threshold t. |
| Lemma 8 | `outputs` | Equality of outputs from the same start is equivalent to equality of net changes. |
| Corollary 9 | `radius` | Truncation at 2 + 2k preserves existence of an endvertex within k steps. |

## Hypotheses

`Pairing` means a fixed-point-free involution. `Reach` allows a relabelling or a switch at each step. `Endvertex` requires a nonisomorphic switch result and every switch result to be isomorphic to that result or to the starting pairing. The origin map and sets of ends and vertices are arbitrary in these results.

`Rule` has a natural input and output count at each index. Theorems 6 and 7 and Corollary 9 assume each input count is at most two. The rules are fixed, with the same indices and rule labels at both starting vectors. `Run` permits unchanged states, while `Neighbor` requires a distinct target.

## Manuscript arguments

The identification of ordinary pseudographs with pairings up to relabelling, the passage to the rules on connected types and the sharpness example for words are outside Lean. The construction using regular trees, the obstruction from rare degrees and the component list for maximum degree two are mathematical arguments in the paper. The [tests](../checks/endvertices.py) concern finite instances and the count rules for tails. The [publisher abstract](https://link.springer.com/chapter/10.1007/BFb0088904#Abs1) supplies the historical evidence for the existence problem.
