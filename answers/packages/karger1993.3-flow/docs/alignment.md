# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/GlobalFlow/Challenge.lean) · [Solution](../lean/palomar/GlobalFlow/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The implementation namespace is `GlobalFlow` and the comparator namespace is `GlobalFlowChallenge`.

| Manuscript | Lean | Statement |
| --- | --- | --- |
| Lemma 1 | bound | The scale conditions imply both numerical estimates for the threshold. |
| Theorem 2 | width | With the degree, imbalance and light mass bounds, every antichain has size at most two. |
| Lemma 3 | clipped | Clipped capacities satisfy the invariant given the cut inequalities, the total bound on clipped mass and the supply bounds. |
| Theorem 4 | split | An optimal pivot balances the induced supplies and preserves both slack bounds in each child. |
| Theorem 5 | combine | The prescribed transfers and the child routings meet every capacity and every supply. |
| Theorem 6 | construct | At width at most two, strong induction using the split and composition constructs an integral routing. |

The variables range over integers and finite vertex sets. The relation points from a component to each one it can reach. The proofs work without reflexive arrows. Incomparability concerns distinct elements. The width argument uses the strict lower closure of an arbitrary antichain and its union with that antichain. The entire component set forms the order in Theorem 6. The recursive domains are subsets carrying the restricted relation.

The routing theorem proves existence by choosing any comparable pair, minimizing over a finite family and applying the same split recursively. The order of evaluation, balanced pivot choice, chain partition, restricted prefix enumeration and circuit costs remain manuscript arguments. The formal statement bounds transfers individually. The manuscript counts the free transfers used by the construction and instantiates the estimates of Lemma 1 on simple paths.

The graph reduction to the quotient, global minimum cut algorithm, rounded maximum flow, lift to original arcs, rational scaling and external matching algorithms are outside the formal scope. The unconditional claim in the manuscript is randomized. The deterministic consequence requires the cited preprint. The independent finite tests give examples and exhaustive small checks of the graph step. No circuit complexity theorem is claimed for the Lean code.
