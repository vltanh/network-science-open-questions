# The source question and the Lean statements

[Luce and Perry, §§2.04 and 2.09](https://doi.org/10.1007/BF02289146) use a symmetric binary matrix $S$ of mutual relations with zero diagonal. Their clique is a complete set of at least three labels maximal under inclusion. Section 3.07 asks for a simple formula using $S^3$. Uniqueness of the symmetric odd root, discussed in §5.12, gives the information in principle. [Luce, pp. 176–177](https://doi.org/10.1007/BF02289199) applies clique detection to another relation for generalized cliques.

## Inputs and selectors

[Defs](../lean/CliqueScores/Defs.lean) expresses these hypotheses as `Mutual S`. The predicate `Complete S C` tests every distinct pair in the finite set $C$. The definition `Clique S C` quantifies over all complete supersets. The test `Selects A C` depends only on a score matrix $A$. It checks the minimum size, the strict threshold on the sum of the principal block, and failure of that threshold for each one-label extension. The maximality argument uses a label in the difference of any strict superset.

The parameter `d` means that the supplied matrix is $B=S^{d+1}$. Even $d$ includes zero, where the estimate starts at $S$ and takes no steps. For the cube $d=2$. The definition `run` takes a map applied to both initial matrices and to each output of a completed update. In `filterMatrix` this map is the identity. In `finiteMatrix` it rounds entries to a dyadic grid. Both use $R=q$, the number of labels. The bounds with a general $R$ use an upper bound on the maximum absolute row sum of $S$.

## Correspondence

The [metadata](../lean/palomar/CliqueScores/formalization.yaml) links the [manuscript](paper.pdf) to the targets in [Solution](../lean/palomar/CliqueScores/Solution.lean).

| Manuscript | Lean statement and argument |
| --- | --- |
| Proposition 1 | [Scores](../lean/CliqueScores/Scores.lean) proves `score_gap` by counting ordered pairs. A missing edge costs at least two. The theorem `selector` converts score errors strictly below one on every set into the equivalence of the predicates. |
| Lemma 2 and equation (5) | [Scalar](../lean/CliqueScores/Scalar.lean) proves `step_interval` and `factor_contraction` without dividing by the spectral factor. This includes a zero eigenvalue. The statements `scalar_error` and `budget` turn the contraction into an absolute error at a specified round. |
| Theorem 3 | [Spectral](../lean/CliqueScores/Spectral.lean) proves `state_eigen` on each eigenvector and `quadratic_error` for every real vector using the spectral theorem. In [Scores](../lean/CliqueScores/Scores.lean), `score_accuracy` applies this to a set indicator. The results `from_power` and `from_cube` give the selection rule. |
| Lemma 4 | [Bounds](../lean/CliqueScores/Bounds.lean) proves `state_bounds` for the Euclidean operator norm. [Stability](../lean/CliqueScores/Stability.lean) proves `update_bound` by telescoping a difference of powers in product order. [Precision](../lean/CliqueScores/Precision.lean) proves `propagated` for any map with uniform operator error at most $\eta$, provided $64^K\eta\le1$. |
| Theorem 5 | The theorem `grid_bound` in Bounds controls the operator norm of entrywise rounding. The statements `finite_accuracy` and `finite_from_power` in Precision give the score error and selector on the specified grid. Intermediate products are exact. |
| Theorem 6 | [Noise](../lean/CliqueScores/Noise.lean) proves `round_power` and `from_measurements`. Precision gives `finite_from_measurements`. In [Sharp](../lean/CliqueScores/Sharp.lean), `sharp_half` gives the common midpoint for distinct clique families on five labels for every odd power. |
| Proposition 7 | [Local](../lean/CliqueScores/Local.lean) gives `local_obstruction` on seven labels. The displayed graphs in the manuscript correspond to labels starting at zero in Lean. They have identical principal square and cube blocks and identical full diagonals of both powers, but the candidate is a maximal triangle in one graph and incomplete in the other. |

Sharpness for larger orders follows by padding the example with isolated vertices. This padding, the small-order radii for cubes, the family with arbitrarily large candidate sets and the discussion of bit complexity are arguments in the manuscript outside the comparator. The formal grid bounds concern real matrix arithmetic with exact rounding. The Python implementation evaluates the quotients by integer division.

## Literature and independent checks

[Godsil, equation (2)](https://arxiv.org/pdf/1010.3231v1#page=8) gives the bordered determinant identity. [Denton, Parke, Tao and Zhang, equations (13)–(16)](https://doi.org/10.1090/bull/1722) give the resolvent expansion and the interpretation of residues at repeated eigenvalues. Weighting a residue by the real odd root of its pole gives the contribution of that eigenspace to the quadratic form of $S$. This specialization of published identities is separate from the polynomial argument. The coupled iteration in the latter argument uses [Guo and Higham, equation (1.4)](https://doi.org/10.1137/050643374) with the state variables $Y=BX$ and $Z=B^dX^{d+1}$.

[The integer checks](../checks/cliques.py) compare the dyadic selector with a direct search over complete supersets on every simple labeled graph through order five for cubes and through order four for first and fifth powers. They test the score bound on all subsets. On the disjoint union of triangles and an isolated label, the check forms the bordered characteristic polynomials by Newton identities. It computes each residue by extracting coefficients after shifting the variable to the corresponding eigenvalue, including for repeated eigenvalues and removable poles. It checks the measurement gaps on small orders, the matching example, the principal-block obstruction and instances of the construction over $\mathbb Z/11$.
