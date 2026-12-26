# The source question and the Lean statements

[Hakimi](https://doi.org/10.1137/0110037) prescribes positive integer degrees on p. 496. His Appendix on p. 505 defines edges with distinct endpoints and defines a circuit by its cyclically ordered edges. Section 5 treats the prohibition of parallel edges as a separate restriction. The noncircuit elements of §7, pp. 504–505 are bridges. For an edge on no circuit, its endpoints are disconnected upon deletion of that copy. The vertices reachable from one endpoint then give a cut crossed by precisely that copy. Conversely a circuit must cross each cut an even number of times. Parallel edges can form a circuit of length two.

The [definitions](../lean/BridgeRange/Defs.lean) use a finite set of labels with a degree function. Label order is irrelevant and degrees can repeat. Each entry in an edge list is an ordered pair of distinct endpoints. Orientation has no effect on incidence counts or cuts. The predicate `Bridge` tests whether the entry crosses a Boolean cut of size one. The function `bridges` sums this indicator over the edge occurrences. The predicate `Robust` requires at least two crossings on every cut separating a pair of labels. On a nonempty graph this means connected and bridgeless.

## Correspondence

The [metadata](../lean/palomar/BridgeRange/formalization.yaml) aligns the [draft](paper.pdf) with the [Solution](../lean/palomar/BridgeRange/Solution.lean) declarations.

| Statement | Mathematical content and proof |
|:---|:---|
| Lemma 1, `bridgeless_iff` | [Robust](../lean/BridgeRange/Robust.lean) constructs a connected bridgeless graph with the required degrees. The induction removes a degree-two vertex by subdivision in reverse or by reducing a dominant entry by two. For larger degrees it reduces the top entries by one. The manuscript takes batches for binary multiplicities. |
| Theorem 2, `spectrum` | [Graph](../lean/BridgeRange/Graph.lean) counts edge occurrences. [Join](../lean/BridgeRange/Join.lean) proves additivity of bridge counts across a cut of size zero or one. [Split](../lean/BridgeRange/Split.lean) recursively obtains a partition. [Blocks](../lean/BridgeRange/Blocks.lean) realizes internal degrees. [Assembly](../lean/BridgeRange/Assembly.lean) pairs outstanding ends at different pieces and proves the equivalence. |
| Theorem 3, `minimum_count` | [Minimum](../lean/BridgeRange/Minimum.lean) proves the lower bound by summing block inequalities. Its construction takes singleton leaves and a single block of the remaining labels when those exist. |
| Lemma 4, `exchange` | [Blocks](../lean/BridgeRange/Blocks.lean) shows that a higher degree can occupy a place in an admissible block if the weight increases by the difference. Applying this to the higher singleton gives the restriction to the largest degrees in the threshold algorithm. |
| Theorem 5, `some_bridge` | [Cuts](../lean/BridgeRange/Cuts.lean) isolates a weight-one block and proves the odd-side inequalities on it and its complement. Decrementing a maximum entry produces the required internal realization. |
| Lemma 6, `partition_gap` | [Partition](../lean/BridgeRange/Partition.lean) shows that a partition with positive bridge count must have separate weight-one blocks for the two odd vertices, with the same total in each. The other direction applies Theorem 5 to the equal-sum split. |
| Lemma 7, `matching` | [Matching](../lean/BridgeRange/Matching.lean) uses distinct degree values as labels. Size forces triples of weight one, parity forces exactly one odd degree in each, and equality of totals forces each target to exceed its paired summands by one. |

The spectrum covers nonnegative degree functions including the empty label set. A singleton of degree zero takes weight zero. The minimum uses `Balanced`, which requires a nonempty set of positive degrees with even sum and no entry above half the sum. The cut test assumes only positivity. The partition gap includes $K=0$, where no even labels occur and the odd labels support a single edge.

The algorithms, running times, connected maximizer argument and complexity classifications are mathematical arguments in the draft. Lean establishes the numerical equivalences used by the reductions. It does not model computational complexity or the hardness proofs of the source problems.

## Independent computations

[The checks](../checks/bridges.py) enumerate symmetric nonnegative integer multiplicity matrices with zero diagonal for nondecreasing positive inputs through order six and maximum degree four. A separate search deletes each edge of multiplicity one and tests reachability of its endpoints. This determines the exact spectrum independently of the block test. The checks compare the minimum, the subset-sum decision test, the results at each threshold and the connected cases. They test the numerical reductions against subset and permutation searches. Inputs with large binary multiplicities exercise the compressed construction.

For the spectrum, `profiles` uses a binomial transform on multiplicity vectors. The degree bound for each weight uses the original order even when only the high-degree labels enter the transform. The inverse transform isolates exact covers at total size equal to the subset size. The dynamic table retains the greatest positive count for each total weight, since the forest requires only a lower bound on that count. The reconstruction chooses legal internal degrees, builds each connected bridgeless piece using integer edge weights, and joins the pieces by repeatedly taking a leaf and a largest remaining demand.

## Literature and scope

[Hakimi, Lemma 1 and Theorem 2](https://doi.org/10.1137/0110037) imply the forest maximum for $m\le n-1$. [Dankelmann and Oellermann, Theorem 1](https://combinatorialpress.com/article/ars/Volume%20077/volume-77-paper-14.pdf#page=3) give optimal local edge connectivity for realizable degrees of minimum at least two. [Cao, Tian and Meng, Lemma 2.3 and Theorem 2.4](https://combinatorialpress.com/article/ars/Volume%20127/volume-127-paper-1.pdf#page=4) give the connected minimum, including the leaf case when $m\ge n$. These facts account for the [partial literature answer](../../../literature--hakimi1962.8--edge-connectivity.json).

[Björklund, Husfeldt and Koivisto, Lemma 4 and Theorem 2](https://doi.org/10.1137/070683933) use covering tuples of prescribed total size to count partitions. The extra weights here track the number of bridge ends and the positive block count. [Karp, problem 20](https://doi.org/10.1007/978-1-4684-2001-2_9) supplies Partition. [Hulett, Will and Woeginger](https://doi.org/10.1016/j.orl.2008.05.004) optimize the number of distinct adjacent pairs. Their [accepted manuscript, Corollary 8](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=6) gives strong NP-hardness of Numerical Matching with Target Sums for pairwise distinct entries across all the lists.
