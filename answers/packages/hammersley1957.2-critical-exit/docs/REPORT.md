# Source interpretation and proof correspondence

[Hammersley](https://doi.org/10.1214/aoms/1177706894) uses P2 and P3(a) on p. 790. The direction of a step matters, and the last step of a walk belonging to a set may leave it. His principal boundary and the expectation in §2 count distinct vertices. The source defining the critical probability is fixed. Problem 1 on p. 792 asks about the supremum over starting vertices at that parameter.

[Allard et al., equations (1) to (3)](https://antoineallard.github.io/contributions/articles/EPL.2012.98.16001.Allard.Exact_solution_of_bond_percolation_on_small_arbitrary_graphs.pdf#page=2) give the rooted component recursion in the [cut test](paper.pdf#page=2). [Tang, Definition 1.4 and Theorem 1.6](https://arxiv.org/pdf/2012.01135#page=3) takes an infimum over separating cutsets, while the prescribed spheres here must work at a common radius. [Van den Berg](https://doi.org/10.2307/1427295) disproves general submultiplicativity. In §6 of the draft the graded hypothesis supplies independence across levels.

## Representation

[Defs](../lean/CriticalExit/Defs.lean) encodes a physical bond by an index, a tail and head, and a flag permitting reverse traversal. A mask is a finite set of open indices. Distinct indices permit parallel bonds. Both directions use the same mask entry. The inductive predicate `Wet` allows every step whose starting vertex lies in the specified set. All probabilities are finite sums of independent bond weights.

[Medium](../lean/CriticalExit/Medium.lean) uses an arbitrary vertex type and a finite outgoing list at each vertex. The list condition gives every permitted step. The layer at index $n$ has distance $n+1$. The source threshold is the supremum of the parameters for which the probabilities of confinement in finite balls approach one. This agrees with the wet-set definition by continuity from below. The response takes values in the extended reals to allow unbounded suprema. [Gate](../lean/CriticalExit/Gate.lean) derives nonempty layers from P3(a). The main criterion uses just nonemptiness at the specified source.

## Main results

| Draft | Proofs |
|:---|:---|
| §2, finite identities | [Law](../lean/CriticalExit/Law.lean) proves the rooted component recursion, the exit formula and confinement by partitioning the masks. [Prices](../lean/CriticalExit/Prices.lean) solves the triangular system and proves both directions of the certificates. |
| Theorems 1 and 2 | [Test](../lean/CriticalExit/Test.lean) proves the cut formula for the threshold and the two-sided test. [Critical](../lean/CriticalExit/Critical.lean) proves `room`, `at_threshold`, `zero_response` and the one-sided `exit_test`. |
| Theorem 3, exploration | [Witness](../lean/CriticalExit/Witness.lean) bounds the spheres. [Space](../lean/CriticalExit/Space.lean) charges the difference of balls. [Average](../lean/CriticalExit/Average.lean) exchanges the unrevealed bonds. [Growth](../lean/CriticalExit/Growth.lean) proves last departure. [Local](../lean/CriticalExit/Local.lean) and [Moment](../lean/CriticalExit/Moment.lean) bound finite exponential moments. |
| Theorem 3, comparison | [Thinning](../lean/CriticalExit/Thinning.lean) multiplies the parameters. [Comparison](../lean/CriticalExit/Comparison.lean) retains a spanning witness and bounds the probability of escaping a ball. [Bound](../lean/CriticalExit/Bound.lean) proves the secant bound and the threshold estimate for an arbitrary real parameter in the stated interval. |
| Theorem 4 | [Gate](../lean/CriticalExit/Gate.lean) proves the sufficient condition at positive threshold and both directions at threshold one. |

The finite moment and escape bounds suffice to prove the threshold statement directly in Lean. The interpretation on an infinite product probability space, monotone convergence for the infinite-set exponential moment and optimization of the displayed bound in §3 are mathematical arguments in the draft.

## Structural results

The hypotheses supplied to the remaining Lean statements are explicit. The following applications have manuscript proofs.

* In §4, [Loss](../lean/CriticalExit/Loss.lean) gives the pointwise excess decomposition and the numerical influence inequality. [Uniform](../lean/CriticalExit/Uniform.lean) gives the degree bound and a uniform decay lemma from quantitative losses. The fresh continuation argument, vertex orbit estimate and construction of the bounded components of heavy links are in the draft.
* In §5, [Tree](../lean/CriticalExit/Tree.lean) proves the logarithmic inequality, time averaging, cancellation, fiber bound and gap from the stated recurrences. The random descending ray, the geometric recurrences and the truncation argument are derived in the draft. The regular example uses [Lyons, Theorem 6.2](https://rdlyons.pages.iu.edu/pdf/rwpt.pdf#page=23).
* In §6, [Loss](../lean/CriticalExit/Loss.lean) supplies the maximal disjoint family, surplus count and gap inequality. [Phase](../lean/CriticalExit/Phase.lean) proves rigidity of the matrix iteration and the row identities. The type graph, planted fork events, survival comparison and cyclic class argument are developed in the draft.

The [statement manifest](../lean/palomar/CriticalExit/formalization.yaml) pairs the mathematical claims with the [independent targets](../lean/palomar/CriticalExit/Challenge.lean). The [Solution](../lean/palomar/CriticalExit/Solution.lean) uses only the proof library. The [finite checks](../checks/cuts.py) enumerate masks with rational weights independently of the proof. A separate read-through checked the source conventions, exploration, heavy-link closure, truncation and disjointness of the planted pairs.
