# Block counts and the formal statements

[Challenge](../lean/palomar/SeparableParts/Challenge.lean) specifies the definitions and theorem statements over Mathlib. [Solution](../lean/palomar/SeparableParts/Solution.lean) imports the proof library. The [comparator](../lean/palomar/SeparableParts/comparator.json) checks the statements across these environments. The [audit](../lean/scripts/Audit.lean) checks the dependencies of the solution and project imports, including private declarations. The permitted foundational axioms are propositional extensionality, quotient soundness and classical choice.

## Graph model

**Realizes** uses the submatrix induced by a finite set $V$ of natural labels. The ambient matrix is symmetric with natural entries and zero diagonal. The prescribed degree at a label is its row sum over $V$. Only entries inside the submatrix affect the result. The list **seq** is a multiset retaining all repeated degrees. **Degrees** requires order at least two, positivity, total $2m$ and maximum $D\le m$.

A **Closed** subset of $V$ has no positive entry to its complement. **Connected** requires each nonempty closed subset to be all of $V$. **Nonseparable** requires order at least two and connectedness both on $V$ and after deletion of any label. This includes the single edge and every positive bundle on two labels. The specialized **Block** predicate uses only local degrees.

| Manuscript | Lean correspondence |
| --- | --- |
| [Realization and equation (2)](paper.pdf#page=3) | [Network](../lean/SeparableParts/Network.lean) proves the size bounds. [Trail](../lean/SeparableParts/Trail.lean) and [Residual](../lean/SeparableParts/Residual.lean) build a matrix by decrementing two demands and construct a spanning cycle. [Results](../lean/SeparableParts/Results.lean) gives **realizes_iff**, **one_block_iff** and **connected_exists**. The realization theorem permits zero demands. The paper uses consecutive intervals of stubs for efficient construction. |
| [Equation (3)](paper.pdf#page=4) | [Terminal](../lean/SeparableParts/Terminal.lean) removes an end block. [Components](../lean/SeparableParts/Components.lean) and [Deletion](../lean/SeparableParts/Deletion.lean) prove that a **Division** into $b$ blocks and $c$ components has exactly $2^c$ closed subsets and satisfies the deletion identity. **decomposition_counts** proves existence and uniqueness of the counts for positive rows. |
| [Degree certificates](paper.pdf#page=4) | [Division](../lean/SeparableParts/Division.lean) extracts a **Parts** certificate from a matrix. [Assemble](../lean/SeparableParts/Assemble.lean) assigns the prescribed labels and glues matrices across one label or disjointly. **graph_parts** is the equivalence for any specified $b,c$. [Main](../lean/SeparableParts/Main.lean) transfers the degree tests to matrix existence. |

## Spectrum

**Achievable** and **ConnectedCount** quantify over all multiplicity matrices realizing the specified degrees. The counts in these predicates are functions of the matrix itself. A witness needs no auxiliary decomposition. Truncated subtraction in the lower bound leaves the maximum unchanged since the leaf bound is nonnegative.

| Manuscript | Lean correspondence |
| --- | --- |
| [Theorem 1](paper.pdf#page=1) | **graph_extrema** gives the least and greatest attainable counts. [HubMinimum](../lean/SeparableParts/HubMinimum.lean) and [Minimum](../lean/SeparableParts/Minimum.lean) prove the minimum by covering the nonleaves and assigning the leaves. [Maximum](../lean/SeparableParts/Maximum.lean) combines the sparse, tree, triangle and small normalized sum cases. [Interval](../lean/SeparableParts/Interval.lean) gives the equivalence in **graph_interval**. |
| [Theorem 2](paper.pdf#page=2) | **connected_extrema** includes the tree boundary $m=n-1$. [Gaps](../lean/SeparableParts/Gaps.lean) supplies **graph_gaps**, ruling out consecutive missing internal counts. |
| [Trees of bundles](paper.pdf#page=7) | **graph_tree** proves that both tests at $n-1$ reduce to **AtRank**. [Rank](../lean/SeparableParts/Rank.lean) reads the last counts from degree certificates. [Tree](../lean/SeparableParts/Tree.lean) proves the weighted tree criterion by the peeling argument on page 8. |
| [Theorem 3 and Lemma 4](paper.pdf#page=9) | **connected_near_rank** uses the normalized sum threshold with the value $2n-2$ removed. **Blocked** is the parameterization in equation (5). [Budget](../lean/SeparableParts/Budget.lean), [Peel](../lean/SeparableParts/Peel.lean), [Exchange](../lean/SeparableParts/Exchange.lean) and [Triangle](../lean/SeparableParts/Triangle.lean) give the induction. |
| [Equations (7) and (8)](paper.pdf#page=16) | **graph_near_rank** and **graph_lower** are the direct unrestricted tests below $n-1$. [NearRank](../lean/SeparableParts/NearRank.lean) admits two components at $n-2$. [Fill](../lean/SeparableParts/Fill.lean) constructs lower counts. |
| [Theorem 5](paper.pdf#page=19) | **graph_connected** uses **ConnectedTest** for all sizes. [Candidates](../lean/SeparableParts/Candidates.lean) expresses the lower test as simultaneous restrictions. **Window** handles size, leaves and the hub inequality. **ParityTest** includes the even upper bound and the forbidden count $m-n$. **PairCheck** covers lists with two marked degrees and all others equal to two. The remaining restrictions exclude the small counts at degrees at most three. [Connected](../lean/SeparableParts/Connected.lean) proves sufficiency by induction. |
| [Equation (9)](paper.pdf#page=19) | **graph_hubs** gives the ranges even when a marked degree is two. [TwoHubs](../lean/SeparableParts/TwoHubs.lean) and [PairProfile](../lean/SeparableParts/PairProfile.lean) use the common degree in one block or the length of the path of bridges. **graph_alternating** gives the odd spectrum on page 2. |

## Frequencies and the hardness reduction

[Theorem 6](paper.pdf#page=26) is **graph_profiles** for $n\ge5$. **Frequencies** assigns each frequency to a distinct value. [Frequencies](../lean/SeparableParts/Frequencies.lean) proves the weighted lower bound by putting the most frequent value first and reducing all remaining multiples. [Safe](../lean/SeparableParts/Safe.lean) rules out gaps. [Unsafe](../lean/SeparableParts/Unsafe.lean) constructs an example with a gap for every excluded profile. [Classification](../lean/SeparableParts/Classification.lean) realizes multisets on labels, obtains sorted frequencies and proves **graph_cap** directly from the uniform multiplicity bound. The discussion of orders below five is in the paper.

[Theorem 7](paper.pdf#page=28) uses **partition_reduction**. [Partition](../lean/SeparableParts/Partition.lean) assigns powers of three in reverse list order. [Spacing](../lean/SeparableParts/Spacing.lean) multiplies the positive differences using factors $\max(1,x-y)$ over ordered offsets. Each unordered pair of distinct offsets contributes its absolute difference. [Sharp](../lean/SeparableParts/Sharp.lean) uses the distinct degrees as vertex labels, proves all smaller connected counts attainable, and equates attainment of $n-1$ with partition of the input. The ratio is expressed as $Rx\le(R+1)y$ for any output terms $x,y$, with $R=2^{n^p}$ in the paper.

The classification of support shapes attaining equality, the bit complexity of the algorithms and reduction, the NP-completeness conclusion and the approximation consequence use the manuscript arguments. The Lean existence proofs do not certify the runtime of the Python implementation.

## Finite verification

[Verification](../checks/verify.py) completes adjacency rows for bounded positive lists and computes components and blocks by depth-first search on the support. The **terminal** recurrence independently peels whole end blocks on additional lists. The tests compare both spectra with the degree formulas. They also check compressed witnesses from [blocks.py](../checks/blocks.py) by vertex deletion and by lowlink decomposition, including cases with large binary entries and permuted labels. Other checks cover the alternating families, the frequency examples and the promised instances against subset enumeration.
