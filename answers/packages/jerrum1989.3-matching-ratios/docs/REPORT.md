# Correspondence of statements and proofs

The [challenge](../lean/palomar/MatchingRatio/Challenge.lean) defines the model independently of the [solution](../lean/palomar/MatchingRatio/Solution.lean). Each result below is in the `MatchingRatioChallenge` namespace. The [audit](../lean/scripts/Audit.lean) checks the declarations of the library and solution, including private helpers. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

## The counting model

In [Defs](../lean/MatchingRatio/Defs.lean) a graph is a finite set of edges, each a set of vertices. The predicate `Pairs` requires cardinality two. A matching lies in `ensemble G` if its edges belong to the graph and distinct edges have no common endpoint. The set `states G A` requires exactly the vertices in $A$ to be free. Its total product weight is $Z(G-A)$, with `ratio` summing weights divided by $Z(G)$. The predicate `Model` requires positive perfect matching weight and weights in $[1,K]$. In [Aggregate](../lean/MatchingRatio/Aggregate.lean), `near` counts matchings missing exactly two vertices and divides by the perfect matching weight.

The matrix entry `C` uses the set $\{u,v\}$. On the diagonal this asks for one hole, impossible by parity. The height is the maximum in a row. The action in [Orbits](../lean/MatchingRatio/Orbits.lean) uses injections on a finite vertex type, hence permutations. They map the edge set into itself, so preserve it, and preserve the weights. No explicit group structure is needed.

## Main bounds

| Statement | Scope in the [paper](paper.pdf) |
| --- | --- |
| `pair_bound`, `ratio_bound` | Theorem 1 with $q$ distinct heights. The base is $1+m(3K^2N^{10}+2K)$ for order $N$ and size $m$. The sum uses at most $N^2$ ordered pairs. |
| `band_bound`, `orbit_bound` | Theorem 1 with the same accounting. A band assignment must bound every height from above within a factor $L$, with endpoints among the actual heights. The orbit version uses a set of representatives. |
| `product_bound`, `volume_sum` | Theorem 2 gives a bound for each height by a product over smaller heights on the same side. The volumes are sums of weights grouped by the height of the endpoint in that side. |
| `bipartite`, `side_orbits` | Theorem 2 with $L=1$ and base $1+4mK$. The side cardinalities multiply the height bound. The representative set need only cover the specified side. |

The exchange inequality in [Mark](../lean/MatchingRatio/Mark.lean) uses closed vertex sets in the union of the two matchings to select a component. [Transport](../lean/MatchingRatio/Transport.lean) bounds the extra-hole error by $N^2 U_S$ in Lemma 3. [WitnessCost](../lean/MatchingRatio/WitnessCost.lean) and [High](../lean/MatchingRatio/High.lean) bound the gain by charging endpoint and partner quadruples. Each matching pair has at most $m$ surplus components. [Layers](../lean/MatchingRatio/Layers.lean) sums the threshold inequalities. [Encode](../lean/MatchingRatio/Encode.lean) constructs the integer score using [the determinant bound](../lean/MatchingRatio/Bound.lean). This proves the stated general base without the tighter per-component sum in Lemma 4. [Bridge](../lean/MatchingRatio/Bridge.lean) and [Volume](../lean/MatchingRatio/Volume.lean) give the one-sided argument including the sum over lower levels.

## Lower bounds and examples

| Statement | Scope |
| --- | --- |
| `root_join`, `extend_roots`, `join_lower` | Section 4.2 in the unit-weight case. [Double](../lean/MatchingRatio/Double.lean) gives the exact product across the joining edge, the inequality for the fresh root and the lower bound on $R$ after joining. |
| `amplify`, `pair_ratio`, `pair_lower` | Section 4.3. [Amplify](../lean/MatchingRatio/Amplify.lean) gives the perfect and terminal-deletion counts for a joining edge between halves, the pair formula and its contribution to the total ratio. |

The sharp constants of Lemmas 3 and 4, the weighted distance bound, the averaging in the bipartite band estimate, the constructions with their asymptotic consequences and the results on cylinders are manuscript arguments. The formal statements do not require any matrix asymptotics or assume a sampling algorithm.

## Checks

* [Height checks](../checks/height.py) enumerate matchings directly by pairing an available vertex. These test the threshold accounting and the sharper constants, the level-volume estimate, weighted cycle layers, odd rooted graphs and the terminal examples including the cubic caps.
* [Cylinder checks](../checks/cylinders.py) use exact transfer counts for small connected bipartite graphs. [Midpoint checks](../checks/cylinders_even.py) test mirror weights and multiple holes, and [profile checks](../checks/cylinders_profile.py) test the geometry of augmentation.
* [Induced grid checks](../checks/cylinders_static.py) test the components and inequalities of the induced grid construction. [Odd strip checks](../checks/cylinders_odd.py) compute the transfer blocks, verify the inequalities isolating the roots and check the link completions.

The tests provide finite evidence. Mathematical assessment of the general statements is separate from replay of the Lean archive.
