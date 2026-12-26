# The Beauchamp index and the Lean statements

The [draft](paper.pdf) studies the sum over vertices of reciprocal transmissions. [Sabidussi (1966), pp. 592, 597–600](https://doi.org/10.1007/BF02289527) takes the center of a tree to consist of the minimizers of transmission. The switch deletes $zw$ and adds $zx$. The verbal admissibility criterion means that the pivot $z$ does not separate $x$ from $w$. It is $d(x,w)\le d(x,z)$. The display on p. 592 compares $d(x,w)$ to $d(w,z)$. Every negative example has $d(x,w)=d(w,z)=1$ and $d(x,z)=2$.

[Definitions](../lean/BeauchampSwitch/Defs.lean) use unweighted undirected simple graphs and rational scores. The distance from a vertex to itself is zero. On connected graphs of order at least two, every denominator is positive. The statements about diameter use bounds on every pair of distances, with a pair attaining the claimed diameter in the examples of Theorem 4.

## Correspondence

The [metadata](../lean/palomar/BeauchampSwitch/formalization.yaml) identifies the declarations exposed by the [Solution](../lean/palomar/BeauchampSwitch/Solution.lean).

| Draft | Proof |
| --- | --- |
| Lemma 1 | [Leaf](../lean/BeauchampSwitch/Leaf.lean) maps each walk by collapsing the leaf onto its neighbor. Applying the contraction in both graphs proves equality on stationary pairs. The score formula even allows reattachment at the same neighbor. |
| Theorem 2 | [Gain](../lean/BeauchampSwitch/Gain.lean) bounds each reciprocal difference before summing. The strict surplus at the attachment points permits equality in the degree test. The old and new graphs are connected. |
| Theorem 3 | [Short](../lean/BeauchampSwitch/Short.lean) excludes walks of length four without immediate reversal using uniqueness of paths. With a switch present the tree is a double star. |
| Theorem 4 | [Family](../lean/BeauchampSwitch/Family.lean) verifies the score expressions and the switch. [Index](../lean/BeauchampSwitch/Index.lean) clears positive denominators and normalizes the polynomial, whose coefficients are positive. The draft uses a termwise bound. |
| Theorems 5 and 6 | [Orders](../lean/BeauchampSwitch/Orders.lean) gives trees meeting the stated median conditions and verifies strict decrease by exact rational arithmetic. |
| Theorem 7 | [Pair](../lean/BeauchampSwitch/Pair.lean) proves a comparison for any permutation by adding the reciprocal inequalities. Only the new graph must be connected in the formal comparison. The hypotheses imply positivity of the old scores. For unreachable pairs Lean uses zero distance. The graph shift application uses connected graphs throughout. |

[Blocks](../lean/BeauchampSwitch/Blocks.lean) represents a class by a distinguished vertex and additional copies. An entry of one specifies adjacency. The diagonal value two describes distinct copies. The step inequalities and decreasing walks prove that the entries are graph distances off the vertex diagonal. Subtracting two in a row corrects the self-distance. Connectivity and a parent map covering the edges give the tree property.

## Scope of the finite calculation

[trees.py](../checks/trees.py) computes exact scores directly from the edges, tests sample family parameters and checks the positive criteria on labeled trees through order six. [orders.py](../checks/orders.py) checks the small-order lower bounds separately from Lean. It considers adjacent moves with nonnegative transmission difference through order 19 and positive difference through order 26. Section 4 reduces an arbitrary admissible move to these steps. The recursion preserves ambient scores in the residual rooted component. Its feasible splits include every real split. Consequently even a positive minimum over this larger set suffices. An infeasible state has no allowable score for the root or no feasible split. The program uses a common multiple of all possible scores and integer arithmetic.

The geometry of the generalized shift in §6 is a direct argument in the manuscript. The permutation inequality on which it relies is a Lean target.

## Literature

[Beauchamp (1965)](https://doi.org/10.1002/bs.3830100205) is the result discussed by Sabidussi on p. 600. Sabidussi’s Proposition 12 requires both graphs to have diameter at most two. Propositions 13 and 14 concern dispersion and the Bavelas index. The counterexample of Fig. 3 concerns a broader graph class.

[Barghi and DeFord (2024)](https://doi.org/10.1016/j.dam.2023.10.017) study rankings of trees by global centrality. [Britz et al. (2025)](https://doi.org/10.1007/s40840-025-01921-6) give bounds on normalized mean closeness, which is $(n-1)\beta/n$. An extremal tree or a bound at fixed order does not specify the effect of an individual switch.

[Frias et al. (2025), Fig. 1 and Lemmas 3–5](https://doi.org/10.3390/math13233812) consider joining pendant paths and use the normalization $(n-1)\beta$. The [partial comparison](../../../literature--sabidussi1966.3--pendant-paths.json) follows the operation described in their figure and prose. The displayed edge lists in Lemma 3 have inconsistent indices. The draft proves the reverse strict comparison directly, with the attachments specified. [Csikvári (2010), Definition 2.1](https://doi.org/10.1007/s00493-010-2516-0) and [Nagar (2023), Definition 3](https://arxiv.org/abs/2307.15979) specify the generalized tree and graph shifts. They transfer every off-path neighbor of the donor. The negative examples leave other neighbors behind.
