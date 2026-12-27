# Formal scope of the shift bounds

[Paper](paper.pdf) · [Challenge](../lean/palomar/ShiftGap/Challenge.lean) · [Solution](../lean/palomar/ShiftGap/Solution.lean) · [Dependency table](paper_routes.tsv)

The comparison uses the namespace `ShiftGapChallenge`. The [proof library](../lean/ShiftGap) and shared definitions use `ShiftGap`.

| Paper | Declaration | Content |
| --- | --- | --- |
| Lemma 1 | `line_three` | Compare the sum of squared pair distances with the costs at the sampled shifts. |
| Lemma 2 | `chord` | Bound the product of the radii by a determinant and projection terms. |
| Theorem 3 | `random_shift` | The mean cost at an independent negative sample is at least one. |
| Theorem 4 | `length_spread` | The squared mean radius is at most one plus the mean absolute difference. |
| Lemma 5 | `at_infinity` | Any simultaneous bound dominates the mean absolute difference. |
| Theorem 6 | `cubic` | The uniform bound satisfies the cubic inequality. |
| Lemma 7 | `witness_formula` | Evaluate the cost for the discrete law at every real shift. |
| Theorem 8 | `sharp_witness` | The discrete law is normalized and has least simultaneous bound 9√5/25. |
| Theorem 9 | `interval` | Bound the infimum from both sides for every admissible lower parameter. |
| Lemma 10 | `area_bound` | Bound the normalized area and signed defect given the scalar side constraints. |

## Probability conventions

`Normalized` requires integrable coordinate and squared coordinate, mean zero and second moment one. The probability hypothesis is separate. The two copies in `cost` are the coordinates of the product measure. The kernel includes a factor of one half. The third copy in `random_shift` is supplied by the outer integral. The law may have unbounded support.

`Bounds μ u` means that $u$ is nonnegative and dominates the cost divided by the root mean square for every real shift. The formal definition of `kappa` takes the infimum of $4u^2$ over these laws and bounds. Theorem 9 uses every nonnegative $r$ with $r^2(1+r)\le1$. In particular one can take the positive root or a rational lower approximation. Its lower inequality is non-strict.

## Outside Lean

The manuscript explains centering and conversion between the simultaneous bounds and the original infimum of suprema. It derives the spectral consequence from the published theorem. The polygon interpretation, reduction to the scalar area lemma, exclusion of equality by compactification and error bounds for the finite grids are manuscript arguments. Lemma 10 takes the algebraic relations as hypotheses. The Lean proof of the discrete example alone makes no assertion about optimality over a class of laws.
