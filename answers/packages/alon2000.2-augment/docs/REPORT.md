# Formalization of diameter-three augmentation

[Paper](paper.pdf) · [TeX](paper.tex) · [Challenge](../lean/palomar/DiameterThree/Challenge.lean) · [Solution](../lean/palomar/DiameterThree/Solution.lean) · [Proof map](alignment.md)

## Statement fidelity

The [definitions](../lean/DiameterThree/Defs.lean) use simple graphs on a common finite type. A step is equality or adjacency. Thus `Three` represents diameter at most three, with equality steps available for shorter paths. A witness has disjoint original and added edges, an order, a bound on the starting degree and an upper bound on the number of additions. `ConnectedWitness` requires an initially connected graph. `ExactWitness` additionally requires a vertex of the given degree. These conditions apply before augmentation. The upper estimates allow overlapping edge sets and arbitrary final degrees.

The maximum saving is the supremum of natural savings certified by budgets. In the paper, a budget $b$ allows $f_3(G)\le b$ by the definition of a minimum. In Lean the construction supplies the graph and a budget directly, and the upper estimates quantify over all augmentations. The main theorem multiplies through by 27 to avoid rounding. The polynomial version of Theorem E uses natural subtraction after the Moore bound. Limits in Theorems B, F and G are statements with a degree threshold for each positive error, uniform in the other parameters.

## Proofs and sources

* [Subdivision](../lean/DiameterThree/Subdivision.lean), the [product](../lean/DiameterThree/Product.lean) and [saturation](../lean/DiameterThree/Saturate.lean) give the [main theorem](../lean/DiameterThree/SavingCube.lean). The paper reads off the exact product degree from subdivision. Lean uses saturation after proving the bound on that degree.
* The [allocation](../lean/DiameterThree/Weights.lean), [mixed walks](../lean/DiameterThree/Mixed.lean) and [padded adjacency matrix](../lean/DiameterThree/Padded.lean) yield the [Moore and excess bounds](../lean/DiameterThree/Envelope.lean).
* Theorem B and the interpolation in Theorems C and D use the [imported degree-diameter theorem](../lean/LeanPool/MooreBound/DegreeDiameter/Theorem11FromProposition31.lean) of Cames van Batenburg and Korsky. Their theorem supplies large cores. A [colouring and duplication argument](../lean/DiameterThree/Prescribed.lean) fills the required orders. The exact criterion uses the lower construction in Theorem B, including its degree choice. The main theorem and its quadratic consequence are independent of the imported result.
* The [surplus budget](../lean/DiameterThree/RobustCost.lean) controls the vertices discarded from the spectral estimate. [Local mass](../lean/DiameterThree/Leverage.lean), [orthogonal projections](../lean/DiameterThree/SpectralWeights.lean) and [logarithmic bounds](../lean/DiameterThree/LogBound.lean) allow the shifted determinant method of Garbe and of the preprint contributed by Henriksson to apply in the presence of added edges. The proof uses explicit bounds for the error terms. No result on the defect in the unaugmented problem is an input to Theorem F.

## Verification and limitations

The [statement check](../checks/challenge.py) compares the shared definitions, theorem headers and [target list](../lean/palomar/DiameterThree/comparator.json). Only the self-contained Challenge uses statement placeholders. The Solution imports the proofs independently. The [axiom audit](../lean/scripts/Audit.lean) checks the library and the compared declarations. The allowed axioms are propositional extensionality, classical choice and quotient soundness. The [paper dependencies](paper_routes.tsv) and [Lean dependencies](lean_routes.tsv) identify the proof route of each compared result.

The comparison concerns the exact formal statements. The explanation by minimum costs, the historical discussion, computational examples and open questions are outside the proof objects. The results leave the optimal size of the deficit below the Moore bound open. See the [reproduction instructions](../README.md) and [credits](../CREDITS.md).
