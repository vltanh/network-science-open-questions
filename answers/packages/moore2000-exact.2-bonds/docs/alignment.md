# Rooted probabilities from partitions

[Manuscript](paper.pdf) · [Challenge](../lean/palomar/BondClusters/Challenge.lean) · [Solution](../lean/palomar/BondClusters/Solution.lean) · [Proof dependencies](paper_routes.tsv)

Statements have namespace `BondClustersChallenge` in the statement file and `BondClusters` in the library. `mass` uses one Boolean per independent bond. `Setoid V` is the partition lattice on the vertices, ordered by refinement. `clusters` is the equivalence closure of the open endpoint pairs. `sizeAt` is the cardinality of the block containing the marked vertex. Finite vertex and partition types carry explicit finite enumeration instances.

| Result | Declaration | Interpretation |
| :--- | :--- | :--- |
| Lemma 1 | `normalized` | Bernoulli configuration masses sum to one. |
| Theorem 2 | `cumulative` | The cumulative join probability is a cut power. |
| Theorem 3 | `inversion` | Möbius inversion gives the exact join law. |
| Lemma 4 | `tie_le` | An edge partition refines a partition exactly when its ends lie together. |
| Lemma 5 | `generated` | Joining the edge partitions of open edges gives connectivity. |
| Theorem 6 | `rooted` | A marked block-size law follows by grouping exact partition masses. |
| Theorem 7 | `graph` | The root size distribution on a finite graph is a sum of powers over nested partitions. |
| Theorem 8 | `gapSum` | The boundary weight and possible root positions give the marked sum. |
| Lemma 9 | `lineCut` | Above the critical circumference some gap exceeds the range. |
| Lemma 10 | `exactCut` | At the critical circumference all short gaps must equal the range. |
| Theorem 11 | `wrap` | The cycle contribution differs from the marked path by an explicit factor. |
| Lemma 12 | `costs` | The boundary exponent updates by a nonnegative increment. |
| Lemma 13 | `cramer` | The range-two transition and Cramer determinants are the printed polynomials. |
| Lemma 14 | `pairCoeff` | The second density coefficient is twice the probability that a specified adjacent pair forms a component. |

Theorem 7 takes a finite graph by its bond endpoints. Theorem 8 uses a finite support index type and a boundary exponent supplied for each support. Theorem 11 uses algebraic variables for size minus one and the cycle boundary exponent. Lemma 13 expands the two determinants directly.

The manuscript gives the interval reduction, the partition lattice factorial evaluation, the bijections for line and ring supports, the combinatorial interpretation of the wrap correction, the transfer algorithm, the rational coefficient extraction and the Perron argument. These applications and the Python implementation are outside the comparator.
