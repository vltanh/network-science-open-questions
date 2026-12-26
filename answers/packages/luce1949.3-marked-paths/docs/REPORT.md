# The source question and the Lean statements

[Luce and Perry, §§2.04 and 2.06–2.08](https://doi.org/10.1007/BF02289146) use a zero-diagonal 0-1 matrix. An $n$-chain has $n+1$ positions. Section 5.03 defines an equal pair, and §5.09 asks for a formula using the earlier redundancy matrices. [Ross and Harary, §7](https://doi.org/10.1007/BF02288782) specify the same requirement. A recurrence on subgraphs, such as [Parthasarathy’s](https://doi.org/10.1007/BF02289697), changes the matrix used in the recursive query.

## Terms and endpoints

[Defs](../lean/MarkedPaths/Defs.lean) uses a function from `Fin n` to the finite vertex type for the vertices after the initial $i$. The functions `weight` and `finish` multiply the arc weights in order and select the last vertex. A weight of zero suppresses an absent arc. The type `Ring` permits noncommutative multiplication. The source counts follow by taking integer weights zero and one.

The definition `redundant` sums words for which the entire vertex list fails `Nodup`. Each word contributes once regardless of how many pairs agree. The independent sum `paths` requires a duplicate-free list containing every vertex of the given finite set. In `double`, distinct endpoints must both belong to a duplicate-free interior list. This forces exactly the prescribed equal pairs, and conversely the equal-pair condition leaves no repeated interior vertex. On the diagonal the endpoints themselves form another pair. The walk $i,a,i,b,i$ with distinct $i,a,b$ illustrates the need to count all positive-length closed walks in $R_n$.

## Correspondence

The [metadata](../lean/palomar/MarkedPaths/formalization.yaml) links the results of the [manuscript](paper.pdf) to [Solution](../lean/palomar/MarkedPaths/Solution.lean).

| Manuscript | Lean statement and argument |
| --- | --- |
| Lemma 1 | [Paths](../lean/MarkedPaths/Paths.lean) proves the total weight identity by splitting words at their first arc. `complement` and `diagonal` give the partitions. [Recurrence](../lean/MarkedPaths/Recurrence.lean) proves `saturation` using the cardinality of the vertex list. |
| Lemmas 2 and 3 | `left_step` and `right_step` split the word with the equivalences for prepending and appending a vertex. The proofs of `drop_ends` and `overfull` use membership and cardinality of the underlying set. The helper `paths_diag` handles equal endpoints. |
| Theorem 4 | [Tables](../lean/MarkedPaths/Tables.lean) proves `lookup_correct` when the query size plus the length is at most the target. `mask_bound` makes every excessive mask zero. In `prediction`, $N=n+1$. The history is an arbitrary function of length agreeing with the true redundancy matrices through $n$. The definition of `table` reads it only at the current length or below. |
| Theorem 5 | `double_eq` multiplies the marked interior by the two outer arcs. `correction_eq` uses the table through $t=N-2$. The right-extension identity and `one_sided` give `full_formula` with history through $N-1$ and the direct diagonal rule. |
| Proposition 6 | `isolate_eq` and `deletion_formula` take $s=t+1$. An isolated vertex has zero incident weights. At positive length this removes precisely the words that visit it. |
| Lemma 7 | [Complete](../lean/MarkedPaths/Complete.lean) computes the integer entry with all interior slots marked by induction. With spare slots, `incidence` sums over one additional mark. Every valid path occurs once for each spare slot. The binomial recurrence gives `complete_entry`. |
| Theorem 8 | [Sharp](../lean/MarkedPaths/Sharp.lean) computes the loss by layers. The tables `cut` and `table` differ initially only on sets of size $r$. The helper `advance_gap` propagates a constant error on the largest retained sets one layer towards the output. Its multiplier is $-(q-2-k)$ for new size $k$. The assembly factor $q-2$ gives the same signed falling factorial as counting ordered prefixes. `sharp_loss` and `sharp_ne` state the error and its nonvanishing. |

The ring-operation estimate counts dense matrix entries and legal sets with indexing supplied separately. The formal bound concerns the size of masks. The truncation result concerns changing those cells to zero in the specified recurrence.

## Literature and independent checks

[Zhuang’s Theorem 4 and its zero specialization, p. 9](https://arxiv.org/pdf/1508.02793v3#page=9) give an inverse for walks avoiding prescribed words. Each arc here has its own letter. A repeated vertex gives a shortest closed interval, which is a rooted simple directed cycle. All its possible roots must be forbidden. Signed clusters use marked occurrences crossing every internal cut between arcs. The empty walk at each vertex contributes the identity matrix. This published specialization is independent of the marked-vertex proofs.

[The enumeration check](../checks/paths.py) tests all binary digraphs through order three with loops allowed and all loopless digraphs of order four through length five. It counts the equal-position pairs directly, forms signed clusters by subsets of cycle occurrences and evaluates the table on the same matrices. For loops the cluster computation forbids cycles on the matrix with loops removed and counts a first loop followed by a simple tail separately. Signed weights and a polynomial in free arc letters test cancellations and order of multiplication. On complete digraphs it checks the effect of deleting the prescribed layer of marks.
