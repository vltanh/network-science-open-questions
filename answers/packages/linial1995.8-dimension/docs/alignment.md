# Formal correspondence

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/RandomMetric/Challenge.lean) · [Solution](../lean/palomar/RandomMetric/Solution.lean) · [Proof dependencies](paper_routes.tsv)

The relation `G` specifies adjacency and `gap` assigns distances 0, 1 and 2. On connected graphs of diameter at most two this is the graph metric. The condition `Code` requires a symmetric adjacency relation, a proper coloring, signs and the within-color correlation bound. A color block is indexed by `Option J`, with the constant coordinate at `none`.

| Manuscript | Lean | Scope |
| --- | --- | --- |
| Theorem 1 | `obstruction` | Norming functionals yield a real matrix with the forced zeros and column rank bounded by dimension plus one. |
| Lemma 2 | `peaks` | Exact value at the peak, vanishing outside its color, and the off-peak bounds. |
| Theorem 3 | `distances` | The supremum norm of the difference of the test vectors equals the prescribed distance. |
| Theorem 4 | `realization` | A subspace of the test space with the stated dimension bound and an isometric realization. |

In Theorem 1, `Fits` bounds the column rank by giving a subspace containing all the columns. Theorem 4 takes the linear image of the block vectors with the inherited norm.

The passage to random graphs, the auxiliary graph law, the application of the minrank theorem, the sign code existence bound, the construction of small color classes and the high probability conclusions are arguments of the manuscript. The [finite checks](../checks/metric.py) exercise the auxiliary graph distribution and the embedding.
