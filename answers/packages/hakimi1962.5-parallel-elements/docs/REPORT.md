# Source interpretation and proof correspondence

[Hakimi](https://doi.org/10.1137/0110037) takes positive degrees on p. 496 and requires distinct endpoints in the Appendix on p. 505. The criterion in §5, p. 502, for edges to be parallel is sharing the same endpoints. Section 7, pp. 504–505 asks for extremal realizations. Counting the edges having this property assigns a pair of multiplicity $a\ge2$ a contribution $a$. Counting copies that must be removed to make the pair simple assigns $a-1$. The separating examples in §1 of the [draft](paper.pdf) exhibit different optimizers in both directions.

## Statements

A degree function on a finite set `S` of labels distinguishes equal entries. [Definitions](../lean/ParallelElements/Defs.lean) represent each undirected edge multiplicity by symmetric matrix entries with zero diagonal. Values outside `S` are ignored. The functions `singles` and `parallels` sum over ordered pairs, so each counts twice the corresponding quantity in the manuscript. The threshold predicates double their right hand sides. The [metadata](../lean/palomar/ParallelElements/formalization.yaml) identifies the [Solution](../lean/palomar/ParallelElements/Solution.lean) targets.

| Manuscript | Lean proof |
|:---|:---|
| Lemma 1 | `counts` in [Layers](../lean/ParallelElements/Layers.lean) partitions the incidence sum. |
| Theorem 2 | `layers` splits repeated entries into doubles and triples and proves the converse by overlay. [Degree](../lean/ParallelElements/Degree.lean) proves sufficiency of `Layer` by reducing two largest positive entries. A layer may have zeros, and the unit layer may have repeated pairs. Only its total edge count is used. |
| Theorem 3 | `singleton_bounds` in [Leaf](../lean/ParallelElements/Leaf.lean) gives a universal lower bound on every feasible singleton budget and a witness for the upper bound. [TripleBound](../lean/ParallelElements/TripleBound.lean) removes bundles without leaving degrees of one. |
| Lemma 4 | `intervals` in [Intervals](../lean/ParallelElements/Intervals.lean) fills integer intervals. The degree function is the residual list $w$. The tests $3p_v\le w_v$ and $p_v\le j$ exclude negative upper endpoints before natural number subtraction. |
| Lemma 5 | `descend` in [Descent](../lean/ParallelElements/Descent.lean) applies to any `Window` with the indicated shift bounds. The formal arguments `l` and `u` are the shifts $\lambda$ and caps $\mu$. The hypotheses follow from $\delta_v=(1-\epsilon)p_v$ and $2r=\sum p_v$. Feasible local intervals have nonnegative shifts and caps. |
| Theorem 6 | `minimum_test` in [Sparse](../lean/ParallelElements/Sparse.lean) gives the equivalence at every threshold. `Mask` describes the reserved graph and `Rigid` excludes a degree-preserving exchange with at most two copies per color on each pair. Each entry in a realization is at most the total edge count. |
| Theorem 7 | `matching` and `padded` in [Matching](../lean/ParallelElements/Matching.lean) prove the additive partition equivalence. The positive labels form a finite set `T`. Extra vertices are distinct natural numbers outside `T` with zero residual degree. The parameter `m` in these targets denotes the half-sum $s$ of residual labels. The function in `Paired` assigns each summand to its center, and each fiber on the summands has size two and sum the center label. |

The equality case of Theorem 3, the scan and its running time, the characterization of rigid graphs by their cycles, the placement of repeated pairs among the highest degrees and the computational complexity arguments are given in prose. Theorem 7 verifies the combinatorial threshold used by the reduction. Its complexity consequence uses a published source problem and explicit numerical offsets.

## Computational checks

The [Python checks](../checks/parallel.py) compare the linear scan with recursive enumeration of upper triangular multiplicities on nondecreasing positive inputs through length eight and maximum degree seven. The enumeration tracks every pair of values of $P$ and $E$ and checks the degree inequality formula for minimum excess. Through length six it tests the minimum parallel count against the reserved-pair search. This search enumerates singleton sets for small examples. It recovers the repeated weights by leaf elimination and the alternating sum around an odd cycle. The running time in §4 of the draft uses the [capacitated matching algorithm](https://doi.org/10.1287/ijoc.7.3.298).

Independent degree-layer enumeration tests the restriction to the candidate values of $z$ in equation (1). The checks include large binary weights, random inputs, the separating examples from §1, the sharp singleton bound and the matching threshold with and without extra labels. Every returned witness is checked for its prescribed degrees and edge counts.

## Literature

[Owens and Trent](https://doi.org/10.1137/0115036) supply the minimum excess criterion as attributed in [Bar-Noy, Böhnlein, Peleg and Rawitz](https://doi.org/10.46298/dmtcs.15158). Their [article, pp. 4–6](https://dmtcs.episciences.org/articles/17238/download#page=4) defines total multiplicity in §2.1 and gives Theorem 4, Corollary 5 and Corollary 7 in §2.2. Hulett, Will and Woeginger discuss [Kleitman’s algorithms](https://doi.org/10.1137/0118005) for the equivalent maximum support objective in §1.

[Will and Hulett](https://doi.org/10.1137/S0895480103432477) study parsimonious realizations. [Hulett, Will and Woeginger](https://doi.org/10.1016/j.orl.2008.05.004) state the component characterization and the hardness of support minimization in [§1, Theorem 2](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=3). Their [Lemma 6](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=5) forces paths in a graph of occupied pairs. For parallel elements, §5 of the draft instead uses the graph of pairs whose multiplicity differs from one, including missing pairs. [Corollary 8](https://cedric.cnam.fr/~bentzc/INITREC/Files/CP7.pdf#page=6) of the accepted manuscript gives strong NP-hardness for distinct entries across all lists in Numerical Matching with Target Sums.
