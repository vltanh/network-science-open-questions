# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/DisjointDensity/Challenge.lean) · [Solution](../lean/palomar/DisjointDensity/Solution.lean) · [Proof dependencies](paper_routes.tsv)

In `DisjointDensity`, an arc relation on a finite type represents an unweighted directed graph. The predicate `Simple` asks for a loopless symmetric relation. `edges` and `missing` count ordered pairs in a product, so a symmetric edge across a cut contributes once. `density` divides by the square root of the product of cardinalities. The sets in `Accepts` must be nonempty and disjoint.

In `Point V` the first coordinate gives the block, and `none` in the optional coordinate represents the symbol $*$. The Boolean sign distinguishes the active ports for the same arc. The relation `build` tests the different-block condition with the signed omission, or the same-block mate insertion. The block size `width V` is $2n(n+1)$ and `half V` is $M$ for $n=2a$. The condition `Meets M B z` uses $M^2\le2B+Mz$, equivalent to $z\ge M-2B/M$ for $M>0$.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Lemma 1 | `regular` | Symmetric loopless input gives a symmetric loopless regular graph of the specified degree. |
| Lemma 2 | `deficit` | A near-maximum score forces coverage, a bound on missing arcs and approximate balance. |
| Lemma 3 | `blocks` | A partition with sufficiently few missing arcs consists of whole blocks. |
| Lemma 4 | `cost` | The missing arcs across whole blocks count twice the original directed cut size. |
| Theorem 5 | `reduction` | Threshold feasibility is equivalent to a bisection of cost at most the budget. |
| Lemma 6 | `sampleCounts` | The projection sums scale once per vertex and twice per loopless arc. |
| Theorem 7 | `scaling` | The upper bounds on disjoint density scale exactly under uniform duplication. |

Theorem 5 allows any arc relation on a type of cardinality $2a$, with $a\ge1$ and $0\le B\le a^2$. Lemma 1 applies separately to the hardness instances. With $C$ the copy type, `blow C H` uses the full product of the copies of each arc's endpoints. The sums over functions in Lemma 6 are finite counts and remain valid if $C$ is empty. Theorem 7 requires $C$ nonempty. The predicate `Upper` clears the denominator for every disjoint pair, including empty sides, where the inequality reads $0\le0$. For a finite graph the optimum is the least nonnegative such bound.

The classification of maximizers, padding and complementation, bit complexity, the appeal to Simple Max Cut, additive approximation hardness and the deterministic factor two guarantee are manuscript arguments. The kernel verification concerns the finite graph statements in the table.
