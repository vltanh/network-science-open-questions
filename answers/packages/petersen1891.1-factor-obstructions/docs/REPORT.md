# Petersen’s primitive graphs and the formal statements

[Petersen, §§2–3, 9, 13–14 and 23](https://doi.org/10.1007/BF02392606) allows repeated pairs and a doubled edge as a cycle. The graphs here exclude loops. At odd degree above one, a regular splitting forces one positive even degree and hence a $2$-factor. A $2$-factor also gives a splitting. In connected graphs the leaves used here are inclusion-minimal parts with a single edge to the rest.

## Literature and scope

[Fan, Liu and Liu, Theorems 4.1 and 4.2](https://doi.org/10.1007/s11425-004-5192-y) locate failure after bridge deletion and give minimum orders. [Van den Heuvel and Toft, Theorems 7–9 and 14](https://doi.org/10.37236/14739) give the independent-set obstruction, maximal graphs without a factor, leaf threshold and equality description. These results settle recognition and construction. The draft uses its own derivation of the independent-set test via the perfect matching theorem.

[Sivashankar, §4](https://arxiv.org/abs/2609.19777v1) gives the uniform packing estimate, the numerical upper bound on loss in simple regular graphs and the construction of [O and West](https://doi.org/10.1002/jgt.20443) witnessing asymptotic sharpness. The draft treats residual deficits, short cuts, arbitrary costs, stability, labelled bridge data and the joint spectrum.

## Formal correspondence

The [challenge](../lean/palomar/FactorObstructions/Challenge.lean) uses a finite type of vertices and a finite type of edge labels. Left and right endpoints encode an unordered pair through incidence. A packing has vertex degrees zero or two. The [solution](../lean/palomar/FactorObstructions/Solution.lean) imports the proof library independently of the challenge. The [metadata](../lean/palomar/FactorObstructions/formalization.yaml) gives the correspondence for each comparator target.

| Manuscript | Lean proof |
| --- | --- |
| [Recognition](paper.pdf#page=2) and Lemma 2 | [Criterion](../lean/FactorObstructions/Criterion.lean) derives the independent-set obstruction from the matching gadget and Tutte’s theorem. Regions can be empty or disconnected. Splitting into components can only increase the surplus. [Primitive](../lean/FactorObstructions/Primitive.lean) excludes positive even regular factors by parity and treats the original splitting condition. |
| [Equation (2) and Theorem 3](paper.pdf#page=4) | [Budget](../lean/FactorObstructions/Budget.lean) expands the deficit and [Classification](../lean/FactorObstructions/Classification.lean) identifies the cases of equality. A nonempty exceptional region is allowed to be a single vertex. |
| [Lemmas 12 and 13](paper.pdf#page=16) | [Matching](../lean/FactorObstructions/Matching.lean) inducts on the sum of order and support size. [Join](../lean/FactorObstructions/Join.lean) uses conditional prices across a tight cut. [GadgetCut](../lean/FactorObstructions/GadgetCut.lean) and [Ports](../lean/FactorObstructions/Ports.lean) handle odd cuts in the lift. [Rounding](../lean/FactorObstructions/Rounding.lean) gives a single packing dominating all feasible vectors for each objective. |
| [Theorem 5](paper.pdf#page=6) | [OptimalSlope](../lean/FactorObstructions/OptimalSlope.lean) proves the box reduction and interpolation. The parameter $s$ in [Envelope](../lean/FactorObstructions/Slope.lean) is bounded by both endpoint expressions, permitting the stated minimum. The inequality holds simultaneously for every feasible vector. |
| [Corollary 6](paper.pdf#page=9) | [Hall](../lean/FactorObstructions/Hall.lean) and [FractionalCover](../lean/FactorObstructions/FractionalCover.lean) produce the fractional witness. [Defect](../lean/FactorObstructions/Defect.lean) proves the large-cut estimate using any upper bound on independent-set deficiency, and the uniform estimate for $d\ge4$. For $d=3$ the uniform estimate follows in the manuscript using Theorem 5 at $h=3,B=1,s=0$. |
| [Theorem 7](paper.pdf#page=10) | [Eliminate](../lean/FactorObstructions/Eliminate.lean) drops degree constraints using the supremum of the price ratios. [Residual](../lean/FactorObstructions/Residual.lean) relates the directional bound to the class error. [Radius](../lean/FactorObstructions/Radius.lean) checks admissible displacements. [Stability](../lean/FactorObstructions/Stability.lean) finds prices for the lower estimate and proves the reverse bound at every price. The infimum is a minimum by compactness as explained in the text. |
| [Corollary 8](paper.pdf#page=11) | [Certificate](../lean/FactorObstructions/Certificate.lean) proves the class-price condition. Only full vertices contribute prices. [Bipartite](../lean/FactorObstructions/Bipartite.lean) treats unit costs without cuts of size two. |
| [Theorems 1 and 9](paper.pdf#page=12) | [Blocks](../lean/FactorObstructions/Blocks.lean) identifies pieces by inseparability under cuts of size at most one. [Omissions](../lean/FactorObstructions/Omissions.lean) proves additivity and the local test. [Leaves](../lean/FactorObstructions/Leaves.lean), [Order](../lean/FactorObstructions/Order.lean) and [Extremes](../lean/FactorObstructions/Extremes.lean) prove the bounds and equality cases. |
| [Theorem 10](paper.pdf#page=14) | The joint target in [Extremes](../lean/FactorObstructions/Extremes.lean) gives the necessary inequalities for positive residual leaf count. |

The explicit sharpness constructions, attainability at prescribed order or leaf count, sufficiency of the joint tests, the switch preserving bridge labels and the algorithmic observations are manuscript arguments.

## Independent checks

[Verification](../checks/verify.py) compares exhaustive edge subsets with optimization by branching on one vertex at a time. It checks all simple graphs on five vertices and all loopless multigraphs on four vertices with multiplicity at most two. It enumerates vertex partitions for the obstruction and deficit tests.

The signed examples cover $3\le d,h\le6$ with box bounds $1,3/2,2$. A parity recurrence minimizes the left side of the blossom inequalities over the odd subsets of each small cut. The program computes the minimum cuts of the simple threshold examples at $d=5$ by enumerating vertex sets in Gray code order. The tree and switch checks construct regular graphs, recover their bridges by depth-first search on edge labels and verify the predicted losses.
