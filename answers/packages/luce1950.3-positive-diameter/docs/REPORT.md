# Positive diameter and the formal statements

[Luce, Section 2, pp. 172–175](https://doi.org/10.1007/BF02289199) allows the endpoints to coincide and requires a positive length. Proper connectivity at budget $n$ is $D^+\le n$. Exact connectivity is $D^+=n$. The question asks for a structural classification by order $m$, arc count $p$ and $n$.

## Relationship with published results

The [published maximum](../../../literature--luce1950.3.json) for ordinary diameter uses distinct endpoints. Its maximizing graphs have a digon through every vertex. Luce bounds the return case separately. At three the bounds tie, giving the extra family on [page 3](paper.pdf#page=3). For $n=m$ the return visits every vertex, giving the [cycle description](../../../literature--luce1950.3--largest-return.json). The other boundary $n=2$ includes the complete digraph.

The [sparse draft](../../luce1950.2-directed-kernels/docs/paper.pdf#page=4) uses the excess $p-m$ and the saving $m-n$. The [dense classification](paper.pdf#page=1) uses $n$ and the deficit $d=U(m,n)-p$. The projection and core arguments work directly on adjacency relations. The [arc spectrum](paper.pdf#page=10) uses the published [ordinary lower bound](../../../literature--luce1950.1.json) and a flower construction. It characterizes the lower endpoint by equality with the minimum for a budget. For general odd diameter the method for obtaining that minimum is a finite search.

## Lean correspondence

[Definitions](../lean/PositiveDiameter/Defs.lean) use a finite vertex type and a loopless relation. `Walk` counts arcs. `Within` requires a positive length for every ordered pair. `Exact` conjoins the upper budget with failure at one less. In a `Profile` an internal layer is a fiber of `level`. The terminal is at target height $n$, even for a return. The finite set `spine` uses one classical choice per internal height. `extras` is its complement, `gaps` is the set of ordered extra pairs with a forward jump of at least two, and `holes` counts omitted allowed arcs.

The [metadata](../lean/palomar/PositiveDiameter/formalization.yaml) identifies the targets in [Solution](../lean/palomar/PositiveDiameter/Solution.lean), in the namespace `PositiveDiameterChallenge`.

| Manuscript | Lean statements |
| --- | --- |
| Lemma 2 | [Witness](../lean/PositiveDiameter/Witness.lean) proves `exact_iff` by clipping positive distances to internal vertices. [Completion](../lean/PositiveDiameter/Completion.lean) gives `completion` by constructing walks for every ordered pair. |
| Equation (2) | [Spine](../lean/PositiveDiameter/Spine.lean) and [Gap](../lean/PositiveDiameter/Gap.lean) count forbidden pairs. [Defect](../lean/PositiveDiameter/Defect.lean) gives `accounting` and `deficit`, correcting for the diagonal of a return. |
| Proposition 3 | `maximum_bound`, `maximum_iff` and `completed_size` give the upper bound and equality conditions. Empty `gaps` is the condition that extras occupy at most two consecutive layers. |
| Lemma 4 | [Twins](../lean/PositiveDiameter/Twins.lean) proves `clean_class`. [Blocks](../lean/PositiveDiameter/Blocks.lean) bounds affected vertices in a class and gives `large_block`. [Support](../lean/PositiveDiameter/Support.lean) proves `localized`, `at_most_two` and `distinguish`. |
| Projection, p. 4 | [Projection](../lean/PositiveDiameter/Projection.lean) proves `within_projection` and `exact_projection` by projecting and lifting positive walks. `twin_projection` identifies the true twin classes in both directions. A merged fiber must have a digon through its image. |
| Theorem 1, reduction | [Core](../lean/PositiveDiameter/Core.lean) proves `capped_order` and `core_bound`. [Degrees](../lean/PositiveDiameter/Degrees.lean) computes the change in size. [Growth](../lean/PositiveDiameter/Growth.lean) and [Reduction](../lean/PositiveDiameter/Reduction.lean) prove `growth` and `reduction` on the option and deletion types. |
| Theorem 1, characterization | [Capping](../lean/PositiveDiameter/Capping.lean) constructs the projection by induction on the order. [Expansion](../lean/PositiveDiameter/Expansion.lean) counts arcs in any expansion whose nonsingleton fibers map to eligible classes. `classification` gives both directions with the class size at the image equal to the minimum of $d+2$ and the original class size. |
| Theorem 1, uniqueness | [Unique](../lean/PositiveDiameter/Unique.lean) proves `unique_core`. Any projections from the same graph to loopless graphs with matching class sizes have isomorphic targets. The proof pairs the classes and chooses an equivalence within each matched pair. |

The sharper bound $h\le n+4d+1+k$ involving the number $k$ of eligible classes, the sharpness examples, concentration, isomorphism counts, boundary arguments and arc spectrum are in the manuscript.

## Computational checks

[Verification](../checks/verify.py) compares the [generator](../checks/dense.py) with successive Boolean reachability products through order five, for all exact sizes and diameters. The direct search imposes nondecreasing outdegrees, attainable by relabelling. The diagonal starts empty in the adjacency matrix.

At deficits zero and one, the checks compare the formulas, the profiles with their deletion test, and expansions of the cores for $3\le n\le8$ through order $n+4d+5$. At deficit two, the program reconstructs the numerator on [page 9](paper.pdf#page=9) by summing $z^{h-n-1}(1-z)^{2-k}$ over all cores, then compares the count at $m=n+12$ against direct profile enumeration. It also tests the sharpness constructions and the flowers used to fill the spectrum.
