# Formal statements and proof coverage

[Manuscript](paper.pdf) · [Definitions](../lean/PrefixTransport/Defs.lean) · [Challenge](../lean/palomar/PrefixTransport/Challenge.lean) · [Solution](../lean/palomar/PrefixTransport/Solution.lean) · [Metadata](../lean/palomar/PrefixTransport/formalization.yaml)

## Interpretation

[Barnes and Hoffman](https://doi.org/10.1016/B978-0-12-566780-7.50007-6) give the transportation constraints in (3.2), the group caps in (3.6) and the update in (3.6a) and (3.6b). Their question on page 14 asks for brevity. The proof concerns the transportation optimization used for graph partitioning bounds. It does not assert that a transportation optimum gives a graph partition.

A Lean `Table` is a real-valued array on natural indices. Its cells start at zero. The active portion has $i<m$ and $j<n$. The prefix $F_{ij}$ in `total x i j` still consists of the first $i$ rows and the first $j$ columns. The field `g i` is the first row index of the group containing $i$, equivalently the number of preceding rows. The fields `first` and `same` mean that the map takes a row to an earlier or equal row and is constant from that row through $i$. Thus its fibres on the active rows are consecutive groups.

The cap at a cell bounds rows from `g i` through $i$ and columns from zero through $j$. The residual in `Greedy` subtracts the earlier group rows through column $j$ and the current row strictly before column $j$. These are the strict predecessors within the group rectangle under the coordinate order defined on page 16. The equivalence in Lemma 1 proves that the update is the original one, including its first step.

## Comparison targets

The exported declarations are in `PrefixTransportChallenge`.

| Manuscript | Declaration | Formal claim |
| --- | --- | --- |
| Lemma 1 | `cumulative` | An output exists. The residual rule is equivalent to the prefix recurrence. |
| Lemma 2 | `greatest` | Greedy prefixes dominate every signed table obeying all prefix upper bounds. |
| Theorem 3 | `nonnegative` | For nonnegative margins and regular caps the output is nonnegative, even without feasibility. |
| Theorem 4 | `feasibility` | Under the cap and balanced margin conditions, feasibility of any table is equivalent to feasibility of the output and to reaching the common total. |
| Lemma 5 | `gap` | For tables with the same margins, the objective difference is the sum of reward mixed differences times prefix differences. |
| Theorem 6 | `optimal` | Given a feasible competitor and regular caps, the output is feasible, dominates the competitor in prefix sums and wins weakly on every supermodular reward. |
| Theorem 7 | `largeTest` | For sufficiently large supplies and demands, nonnegative output is equivalent to regularity of the caps. |

In the corner argument the manuscript temporarily gives each group zero border caps. Lean treats the border directly by cap nonnegativity and monotonicity. This is the same descent, with $r+s$ as decreasing measure. In the objective identity the prefix differences vanish at the full row and column boundaries, so values of the reward outside the active array multiply zero. No external optimization result is an input to the proofs.

## Verification

[Audit.lean](../lean/scripts/Audit.lean) traces the declarations in the library and Solution. The [proof routes](paper_routes.tsv) specify dependencies among the numbered manuscript statements. The comparator permits `propext`, `Classical.choice` and `Quot.sound`. Statement placeholders belong to Challenge. The [replay script](../checks/replay.py) compares fresh exports with Lean, Nanoda and verified Con-Ron.

The [finite tests](../checks/rectangles.py) compute the residual rule in row order and the prefix recurrence in column order. They enumerate consecutive groups and small integer cap arrays, including negative caps, and balanced nonnegative integer margins of total at most two in dimensions $2\times2$ and $3\times2$. They compare the output with all integer feasible tables at those margins, test the descent inequalities, and check the objective identity for a supermodular reward. The large-margin criterion runs separately. The manuscript example and a fractional grouped instance use exact arithmetic.

## Related work and scope

A search on 27 December 2026 covered the original chapter, its citation chain, the subsequent transportation literature, arXiv, GitHub, indexed Lean discussions, Palomar and Zenodo metadata. [Barnes and Hoffman (1985)](https://doi.org/10.1137/0606048) report greedy optimality for leading-rectangle bounds. [Burkard, Klinz and Rudolf (1996), §3.4](https://doi.org/10.1016/0166-218X(95)00103-X) describe the single-prefix version. The [Hoffman and Veinott (1993) abstract](https://research.ibm.com/publications/staircase-transportation-problems-with-superadditive-rewards-and-cumulative-capacities) reports a greatest cumulative flow and supermodular optimality in a staircase model. The 1985 and 1993 comparisons are limited to their abstracts. Priority and relative proof length remain unverified.

The test in Theorem 7 concerns signs before feasibility testing. A different question is to characterize when every feasible choice of margins for a fixed cap array yields nonnegative output. The feasible example in the manuscript shows that monotonicity alone does not suffice.
