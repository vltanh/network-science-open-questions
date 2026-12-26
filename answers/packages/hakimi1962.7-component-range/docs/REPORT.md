# The source question and the Lean statements

[Hakimi](https://doi.org/10.1137/0110037) prescribes a nondecreasing list of positive integers on p. 496. The definition in the Appendix on p. 505 requires distinct endpoints. Section 5 imposes absence of parallel elements as a separate restriction. The maximally connected parts in §7, pp. 504–505 are the components of §3, pp. 498–499.

[Definitions](../lean/ComponentRange/Defs.lean) take a finite set of labels and a degree function. This preserves repeated entries without imposing an order. The edge list stores both endpoints of each copy. `Within` excludes loops and requires both endpoints to be in the label set. A set is closed if each edge meets it at both endpoints or neither. A minimal nonempty closed set is a component, since it contains the entire set reachable from any of its members, which is itself closed. `components` selects such sets from the powerset, and `Attains` counts them for a realizing edge list.

## Correspondence

The [metadata](../lean/palomar/ComponentRange/formalization.yaml) identifies the [Solution](../lean/palomar/ComponentRange/Solution.lean) targets for the [manuscript](paper.pdf).

| Statement | Meaning in Lean |
|:---|:---|
| `connected_iff` | [Graph](../lean/ComponentRange/Graph.lean) proves the edge bounds for connected realizations. [Connected](../lean/ComponentRange/Connected.lean) reduces a smallest positive entry and a largest entry on a different vertex. The connected realization on the reduced set extends by a single edge. |
| `spectrum`, `interval`, `at_least`, `extrema` | [Realizations](../lean/ComponentRange/Realizations.lean) identifies component counts with partitions into full blocks. [Spectrum](../lean/ComponentRange/Spectrum.lean) splits off a pair of leaves if a balanced block lacks enough edges for connectivity. A block with an edge above the tree bound can merge with another full block. This gives the exact interval of Theorem 1. |
| `peel`, `exchange` | [Packing](../lean/ComponentRange/Packing.lean) separates the block containing any prescribed label. Lemma 2 exchanges equal entries across disjoint balanced blocks. |
| `parity_bound`, `narrow` | [Parity](../lean/ComponentRange/Parity.lean) proves Theorem 3. `residual` contains values of odd multiplicity and `residualOdd` contains the odd values among them. Their cardinalities are $r$ and $r-e$. Substitution of $n=2P+r$ translates the linear inequalities into the formula of the draft. The converse peels equal pairs while possible, then triples or quadruples with even sums. |
| `matching` | [Matching](../lean/ComponentRange/Matching.lean) uses the distinct degree values as labels. Tight size, parity and mass bounds force every block to be an additive triple as in Lemma 4. |

The general spectrum includes the empty set with zero components. The interval and extrema statements assume a balanced nonempty set. Zero-degree vertices are outside these hypotheses and each contributes one isolated component.

The manuscript gives the optimization and complexity arguments in prose. They include reconstruction from the partition recurrence, the running times for distinct values and exceptional values, the example at the cutoff, and the encoding from Numerical Matching with Target Sums. The Lean statement for matching concerns the resulting additive triples. A proof of NP-completeness would additionally require a computational model and the complexity of the source problem.

## Independent computations

[The exact checks](../checks/components.py) compare the block recurrence with an enumeration of all upper triangular edge multiplicities for nondecreasing positive lists through length six and maximum degree four. The recurrence tests connected realizability of each candidate block, independently of the dynamic program on distinct values. Larger examples test the exceptional-value reduction, changes of donor parity, the cutoff family and binary multiplicities. Enumeration of permutations tests the matching encoding.

The connected construction in the checks uses integer edge weights. For a full block with $n$ vertices and $m$ edges, put $h=m-n+1$. Choose tree degrees between $\max(1,d_i-h)$ and $d_i$ summing to $2(n-1)$. The lower bounds fit because at least two entries above $h$ save $2h$ from the total, while a sole entry above $h$ needs at most $m-h=n-1$. With no such entry all lower bounds are one. The remaining degrees have sum $2h$ and maximum at most $h$. The code constructs the tree by removing leaves, adds a realization of the residual degrees by matching opposite half-intervals, and checks connectivity and the resulting degrees.

## Literature

[Hakimi, Lemma 1 and Theorem 2](https://doi.org/10.1137/0110037) give the switch and the connected criterion. [Horvát and Modes](https://doi.org/10.1088/2632-072X/abced5) describe the connected construction in [Theorem 7 of their preprint](https://arxiv.org/pdf/2009.03747#page=10).

[Delen and Cangul](https://doi.org/10.1007/s10114-018-8086-6) permit loops. [Demirci and Cangul, equation (2) and Figures 1–2](https://doi.org/10.1051/itmconf/20203401002) describe the associated component construction. Loops allow a positive even degree on a singleton.

[Hulett, Will and Woeginger](https://doi.org/10.1016/j.orl.2008.05.004) minimize support edges. Their [accepted manuscript, Lemma 6](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=5) uses an edge budget to force paths on triples. A maximum component count alone permits triangles. [Corollary 8](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=6) gives strong NP-hardness of Numerical Matching with Target Sums even when all the integers in the three lists are pairwise distinct.
