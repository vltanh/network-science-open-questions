# The source question and the Lean statements

[Luce and Perry, §§2.04 and 5.10–5.12](https://doi.org/10.1007/BF02289146) take a binary matrix on labeled individuals with zero diagonal. The relation need not be symmetric. They ask for sufficient conditions for uniqueness from a power that use the specialized entries. The power uses ordinary multiplication, so entries count walks, including walks that repeat vertices.

## The published answer

[Higham and Lin, Theorem 3.5, p. 454](https://www.maths.manchester.ac.uk/~higham/papers/hili11.pdf#page=7) show that for irreducible $B$ with Perron vector $v>0$ and spectral radius $\rho>0$, each nonnegative root $Y$ of order $n$ scales to a stochastic matrix. Taking the row sums of $\rho^{-1/n}D^{-1}YD$, with $D=\operatorname{diag}(v)$, gives $Yv=\rho^{1/n}v$. A binary row on label $i$ picks a subset of the other labels. A unique subset attaining the target forces that row. This specialization addresses the directed question for any positive exponent, including even powers of singular relations.

[Kranda, Theorem 2.2 and Corollary 2.3](https://arxiv.org/pdf/1207.3122v1#page=3) and [Azogagh et al., Proposition 1](https://doi.org/10.1145/3711896.3736988) give the neighbor degree sums for symmetric squares. The walk columns obtained by interleaving the powers of $B$ on $\mathbf1,d$ give the published rank test of [Liu and Siemons](https://arxiv.org/pdf/1911.00062v3#page=3). [Zhu and Yue](https://arxiv.org/pdf/2609.36895v2#page=2) and [Farrugia](https://arxiv.org/pdf/2612.33579v1#page=7) treat ambiguities from walk matrices of corank two. The example on [p. 7](paper.pdf#page=7) discriminates between matrices even after their walk columns and commutation with the observed square agree.

## Formal correspondence

[Defs](../lean/BinaryRoots/Defs.lean) uses real matrices on a finite type. `Binary` includes the zero diagonal. `Hits` matches each probe against an indicator row. In the square results a plain matrix product $X X=B$ is used for $X^2=B$. The [metadata](../lean/palomar/BinaryRoots/formalization.yaml) indexes the comparator statements in [Solution](../lean/palomar/BinaryRoots/Solution.lean).

| Manuscript | Lean statements and interpretation |
| --- | --- |
| Theorem 1 | [Powers](../lean/BinaryRoots/Powers.lean) proves `probe_action` from a one-dimensional eigenspace. `power_unique` assumes that rows matching all probes are unique. Separation by any subfamily implies this hypothesis. |
| Theorem 2 | [Split](../lean/BinaryRoots/Split.lean) proves `excess_nonnegative` by summing nonnegative cross terms. `tight_square` and `unique_split` give the equivalence and unique decomposition. `forced_symmetry` and `uniqueness_reduction` handle the zero labels, including the insertable arc. |
| Lemma 3 | [Linear](../lean/BinaryRoots/Linear.lean) proves `root_constraints` and `constraints_range`. The definition `Constraints` imposes the homogeneous equations on $\mathbf1,d$ and $\ker B$. Commutation then forces vanishing on every walk column. The helper `preserves_residual` proves invariance for a root. |
| Theorem 4 | `count_roots` injects roots into binary functions on detecting coordinates. [Dimension](../lean/BinaryRoots/Dimension.lean) proves `dimension_bound` by successive cuts and `defect_bound` by selecting pivot labels and one entry per off-diagonal pair. The Lean statements bound root cardinalities separately by $2^h$ and $2^{\binom r2}$. The principal-block dimension comparison is in the manuscript. |
| Proposition 5 | [Frame](../lean/BinaryRoots/Frame.lean) proves `recover_difference` and `diagonal_test`. The hypothesis asks directly that the diagonal evaluations on symmetric residual matrices have trivial kernel. The trace-pairing rank formula gives this condition in the manuscript. `residual_line` uses the trace of the compression when $r=1$. |
| Theorem 6 | [Plane](../lean/BinaryRoots/Plane.lean) proves `plane_test` for a symmetric root $X$ and a symmetric binary candidate $Y$. The condition `Constraints B (X - Y)` is exactly the homogeneous form of the candidate equations. The helper `candidate_square` places $X^2-Y^2$ in the same space. Equality of the two compressed traces and of the traces of their squares gives the dichotomy. `residual_plane` handles a nonscalar observed block and directed competitors. |
| Theorem 7 | [Signs](../lean/BinaryRoots/Signs.lean) proves `spectral_test`. Commutation with a diagonal matrix having injective diagonal forces a diagonal root. The target $t$ is the trace of a reference root on the residual space, computable by the complementary action in equation (6). |

`Frame` supplies orthonormal columns in the residual space whose projection fixes that space. The real spectral theorem supplies an eigenbasis when one is needed. The manuscript uses standard existence of bases, the published scaling and probability estimates, the elimination cost and the examples outside the comparator.

## Independent checks

[The enumeration](../checks/roots.py) forms every zero-diagonal binary matrix through order four, groups them by square and compares each equality case with all ways to add a digraph having square zero. It enumerates symmetric matrices through order five and filters by degrees, neighbor degree sums, commutation and the kernel. Rational elimination gives the residual and homogeneous dimensions and the diagonal rank. On a residual plane, the check compares all candidates with the actual square roots according to their common trace.

The path and the matrix on [p. 7](paper.pdf#page=7) exercise both trace cases. The singular directed example checks the polynomial, primitivity, the coefficient determinant, the rational relation and distinctness of the subset sums using integer coefficients in the power basis. [O’Rourke and Touri, Theorem 1.4](https://arxiv.org/pdf/1511.05080v2#page=2) supplies the probability estimate for full walk rank in the application to random simple graphs.
