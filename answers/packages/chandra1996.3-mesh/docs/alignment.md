# Manuscript and Lean

The [shared definitions](../lean/MeshWalk/Defs.lean) use an integer lift `height`. The property `allFloors` tests every assignment of column signs for coverage of all height residues. The relative array `relative` encodes sign products by Boolean exclusive-or. The function `tensor` applies a vector transformation on rows and then columns. Quadratic estimates use the ordinary real coordinate pairing, with the normalization in the application obtained by uniform scaling.

| Manuscript | Declaration in `MeshWalk` | Scope |
| --- | --- | --- |
| Lemma 1 | `discoveryCost` | Combine discovery and branching inequalities. |
| Theorem 2 | `necessaryEnergy` | A signing with bounded heights forces a lower bound on the energy under residue coverage. |
| Lemma 3 | `signPairs` | Count relative sign fields for two independent arrays. |
| Lemma 4 | `verticalStep` | Resolve the conditional pair update into mean and signed terms. |
| Lemma 5 | `tensorEstimate` | Pass a one-dimensional norm estimate to the product. |
| Lemma 6 | `complementaryGap` | Strict gap from the scaled inequalities for the horizontal mean and fluctuations. |
| Theorem 7 | `groundEstimate` | Absorb the interaction of the lowest modes with their complement. |
| Lemma 8 | `operatorStep` | Derive square-norm control by polarization. |
| Theorem 9 | `operatorPowers` | Bound every power of a symmetric operator from two-sided form estimates. |
| Lemma 10 | `survival` | Bound a zero set by the relative variance. |

See the [Challenge](../lean/palomar/MeshWalk/Challenge.lean), [Solution](../lean/palomar/MeshWalk/Solution.lean), [comparator](../lean/palomar/MeshWalk/comparator.json), [labels](paper_labels.tsv) and [proof dependencies](paper_routes.tsv).

The graph interpretation, discovery strategy, dyadic decomposition and use of Banaszczyk's theorem are manuscript arguments. The calculation of the joint walk, sine and Fourier estimates, application of the inequalities to its invariant subspaces, exponential moment and asymptotic probability bounds are outside the Lean proofs. In particular, Theorem 9 assumes the two-sided form bound on the given operator. The manuscript derives it for the joint walk in a good sign field.
