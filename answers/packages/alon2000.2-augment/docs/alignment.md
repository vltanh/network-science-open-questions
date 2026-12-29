# Formal correspondence

[AMS manuscript](paper.pdf) · [Challenge](../lean/palomar/DiameterThree/Challenge.lean) · [Solution](../lean/palomar/DiameterThree/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In namespace `DiameterThree`, `Bounded` applies to the original graph. The relation `Step` permits equality or adjacency. Thus `Three` says every pair admits a walk of length at most three, allowing a shorter walk to be padded by equality. The witness includes an order equality, a degree bound, disjointness of the edge sets, the augmentation budget and the distance bound. The upper bound holds even for overlapping edge sets.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | [`spokesTransfer`](../lean/DiameterThree/Subdivision.lean) | Subdivision at a core vertex and restoration by one spoke per new vertex. |
| Theorem 2 | [`connectedTransfer`](../lean/DiameterThree/Subdivision.lean) | The second layer supplies spokes at cost at most D(D−1). |
| Theorem 3 | [`connectedCube`](../lean/DiameterThree/Product.lean) | A connected product construction at actual degree 3(q−1). |
| Theorem 4 | [`mooreBound`](../lean/DiameterThree/Envelope.lean) | The saving is at most the ordinary Moore bound at degree bound at least seven. |
| Theorem 5 | [`excessBound`](../lean/DiameterThree/Envelope.lean) | Quantitative penalty for order above the Moore bound. |
| Theorem 6 | [`extremal`](../lean/DiameterThree/Optimum.lean) | Comparison with the largest diameter-three core of bounded degree. |
| Theorem 7 | [`uniformAsymptotic`](../lean/DiameterThree/CoreLimit.lean) | Sharp leading constant uniformly over positive orders as the degree bound grows. |
| Theorem 8 | [`quadraticImpossible`](../lean/DiameterThree/CoreLimit.lean) | Failure of every real quadratic bound at each sufficiently large actual degree and every order at least its cube. |
| Lemma 9 | [`select`](../lean/DiameterThree/Reps.lean) | A representative for every isolate or vertex adjacent to a leaf. |
| Lemma 10 | [`weighted`](../lean/DiameterThree/Charge.lean) | Edge count and weighted sum over directed incidences. |
| Lemma 11 | [`coverage`](../lean/DiameterThree/Reach.lean) | Neighbourhood bounds and the cover of ordered pairs by rectangles. |
| Theorem 12 | [`upper`](../lean/DiameterThree/Upper.lean) | Universal cubic bound on the saving. |
| Lemma 13 | [`smallSet`](../lean/DiameterThree/Core.lean) | Existence of a small dominating set by taking a closed ball. |
| Lemma 14 | [`lift`](../lean/DiameterThree/Lift.lean) | Extension by a star for arbitrary additional order. |
| Theorem 15 | [`cube`](../lean/DiameterThree/Cube.lean) | Finite graph construction for all positive alphabet sizes. |
| Theorem 16 | [`refutation`](../lean/DiameterThree/Refute.lean) | Failure of every quadratic bound beyond every degree threshold at arbitrarily large orders. |
| Theorem 17 | [`transfer`](../lean/DiameterThree/Transfer.lean) | Savings at larger orders from any given diameter-three graph. |

The predicate `Spokes` permits a core step to a vertex in the closed neighbourhood of the centre or in the chosen set. Repeated subdivision realizes the connected extension. `ConnectedWitness` requires the initial graph to be connected, and `ExactWitness` additionally records a vertex of degree exactly the given bound. The construction can add incident edges to reach that degree.

The [matrix estimates](../lean/DiameterThree/Kernel.lean), [path cover](../lean/DiameterThree/Paths.lean), [leaf allocation](../lean/DiameterThree/Weights.lean) and [mixed terms](../lean/DiameterThree/Mixed.lean) give the finite upper bounds. In Theorem 5, the natural subtractions are the positive part of the excess and the nonnegative deficit from Theorem 4. The formula covers zero excess.

The quantity `savings test n D` is the supremum of nonnegative integer savings witnessed by the indicated predicate. Theorem 7 uses a single degree threshold for all positive orders. Its proof takes a core supplied by [Theorem 1.1 of Cames van Batenburg and Korsky](https://arxiv.org/abs/2608.03965v1). The [imported theorem](../lean/LeanPool/MooreBound/DegreeDiameter/Theorem11FromProposition31.lean) proves the convergence of the maximal order using extended diameter. The [bridge](../lean/DiameterThree/CoreLimit.lean) translates its walks to the padded steps and its degree condition to the neighbourhood cardinalities.
