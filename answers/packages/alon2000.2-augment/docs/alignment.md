# Correspondence with the paper

[Scope and verification](REPORT.md) · [Proof dependencies](lean_routes.tsv)

| Paper | Library proof | Statement |
| --- | --- | --- |
| Main theorem | [`cubicSaving`](../lean/DiameterThree/SavingCube.lean#L14) | Connected construction at every actual degree D ≥ 3 and every order at least (⌊D/3⌋+1)³, saving at least D³/27. |
| Lemma 1 | [`spokesTransfer`](../lean/DiameterThree/Subdivision.lean#L163) | Subdivision at a core vertex and restoration by one spoke per new vertex. |
| Theorem 2 | [`connectedTransfer`](../lean/DiameterThree/Subdivision.lean#L196) | The second layer supplies spokes at cost at most D(D−1). |
| Theorem 3 | [`connectedCube`](../lean/DiameterThree/Product.lean#L13) | Triples, subdivision and degree saturation give actual degree 3(q−1). |
| Corollary 4 | [`quadraticImpossible`](../lean/DiameterThree/SavingCube.lean#L33) | The elementary cubic construction refutes every real quadratic saving bound at every sufficiently large actual degree, for all orders at least D³. |
| Theorem A | [`mooreBound`](../lean/DiameterThree/Envelope.lean#L118) | The saving is at most the ordinary Moore bound at degree bound at least seven. |
| Equation (1) | [`extremal`](../lean/DiameterThree/Optimum.lean#L97) | Comparison with the largest diameter-three core of bounded degree. |
| Theorem B | [`uniformAsymptotic`](../lean/DiameterThree/CoreLimit.lean#L54) | Sharp leading constant uniformly over positive orders as the degree bound grows. |
| Theorem C | [`prescribedOrder`](../lean/DiameterThree/Prescribed.lean#L227) | Existence at every positive order below any fixed fraction of D³, by duplicating vertices. |
| Theorem D | [`exactCriterion`](../lean/DiameterThree/Prescribed.lean#L261) | Necessary and sufficient conditions on order and saving, with actual maximum degree D. |
| Theorem E | [`excessBound`](../lean/DiameterThree/Envelope.lean#L126) | Quantitative penalty for order above the Moore bound. |
| Theorem F | [`robustMoore`](../lean/DiameterThree/Robust.lean#L37) | Cost for an initial graph of order n near the Moore bound. All degrees after augmentation are allowed. |
| Theorem G | [`savingDefect`](../lean/DiameterThree/Defect.lean#L16) | The square-root loss in the saving holds uniformly in the order. |
| Equation (2) | [`mooreCost`](../lean/DiameterThree/Defect.lean#L22) | At the Moore order the required budget grows at least as D to the power 3/2. |
| Lemma 5 | [`select`](../lean/DiameterThree/Reps.lean#L29) | A representative for every isolate or vertex adjacent to a leaf. |
| Lemma 6 | [`weighted`](../lean/DiameterThree/Charge.lean#L72) | Edge count and weighted sum over directed incidences. |
| Lemma 7 | [`coverage`](../lean/DiameterThree/Reach.lean#L85) | Neighbourhood bounds and the cover of ordered pairs by rectangles. |
| Theorem 8 | [`upper`](../lean/DiameterThree/Upper.lean#L36) | Universal cubic bound on the saving. |
| Lemma 9 | [`smallSet`](../lean/DiameterThree/Core.lean#L15) | Existence of a small dominating set by taking a closed ball. |
| Lemma 10 | [`lift`](../lean/DiameterThree/Lift.lean#L68) | Extension by a star for arbitrary additional order. |
| Theorem 11 | [`cube`](../lean/DiameterThree/Cube.lean#L15) | Finite graph construction for all positive alphabet sizes. |
| Theorem 12 | [`refutation`](../lean/DiameterThree/Refute.lean#L15) | Failure of every quadratic bound beyond every degree threshold at arbitrarily large orders. |
| Theorem 13 | [`transfer`](../lean/DiameterThree/Transfer.lean#L15) | Savings at larger orders from any given diameter-three graph. |
