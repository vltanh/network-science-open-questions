# Spanning-tree counts and the formal statements

[Challenge](../lean/palomar/TreeCounts/Challenge.lean) gives the definitions and theorem statements using Mathlib. [Solution](../lean/palomar/TreeCounts/Solution.lean) imports the proof library. The [comparator](../lean/palomar/TreeCounts/comparator.json) checks the statements in the two environments. The [audit](../lean/scripts/Audit.lean) checks axiom dependencies of the solution and its project imports, including private declarations. The permitted foundational axioms are propositional extensionality, quotient soundness and classical choice.

## Model and interpretation

The finite type $V$ labels vertices. A matrix satisfying **Realizes** is symmetric, nonnegative, zero on the diagonal and has the prescribed natural row sums. **Whole** requires every entry to be an integer. **Winner** and **Minimizes** quantify over all such integral realizations. **count** is the principal cofactor of the row-sum Laplacian at a distinguished vertex $h$. Its interpretation as a count of spanning trees, with parallel choices distinguished, uses the matrix-tree theorem in the [manuscript](paper.pdf#page=2).

In Lean $p_i=\sqrt{w_i}$ and **total** is $W=\sum_i p_i^2$. This $p_i$ differs from the fractions used to solve the scalar equation on page 3. **Feasible** uses row sums of the centre. **Calibrated** identifies them with the given positive degrees of even sum. **Interior** requires positive degrees of even sum and $2d_i<\sum_j d_j$ at every vertex. An index $h$ supplies a vertex, so the proximity theorem has a nonempty index set.

## Maximum

| Manuscript | Lean proof |
| --- | --- |
| [Real optimum](paper.pdf#page=3) and equation (3) | [Calibrate](../lean/TreeCounts/Calibrate.lean) obtains the parameters by the intermediate value theorem. [Cofactor](../lean/TreeCounts/Cofactor.lean) proves the rank-one determinant identity for a symmetric row-zero matrix. [Laplacian](../lean/TreeCounts/Laplacian.lean) gives **normalized_count** with the denominator cleared. [Optimal](../lean/TreeCounts/Optimal.lean) proves strict real optimality. |
| [Lemma 2](paper.pdf#page=5) | [Target](../lean/TreeCounts/Target.lean) proves the cut bounds. [Replicate](../lean/TreeCounts/Replicate.lean) and [Residual](../lean/TreeCounts/Residual.lean) handle copies and demands. [SlotsRound](../lean/TreeCounts/SlotsRound.lean) checks the odd cuts of a perfect matching instance. [DemandRound](../lean/TreeCounts/DemandRound.lean) projects the [matching](../lean/TreeCounts/Matching.lean) to an integral choice of copies. [Variance](../lean/TreeCounts/Variance.lean) minimizes a linear majorant of the normalized squared errors. This avoids constructing the full convex combination. [Rounding](../lean/TreeCounts/Rounding.lean) gives **round_centre** over ordered matrix entries. |
| [Lemma 3](paper.pdf#page=6) and Theorem 1 | [Spectrum](../lean/TreeCounts/Spectrum.lean) controls the squared error by comparison with the rounded witness. [FindStep](../lean/TreeCounts/FindStep.lean) and [Move](../lean/TreeCounts/Move.lean) implement the signed circulation argument. [Resolvent](../lean/TreeCounts/Resolvent.lean) supplies the determinant comparison. [Localization](../lean/TreeCounts/Localization.lean) gives the coordinate estimate. [Main](../lean/TreeCounts/Main.lean) proves **proximity**, including existence of a unique real optimum and existence of an integral maximizer. The $18N$ conclusion applies even when every integral count vanishes. |
| [Weighted error](paper.pdf#page=7) | [Order](../lean/TreeCounts/Order.lean) constructs the rank. [Displacement](../lean/TreeCounts/Displacement.lean) proves **displacement** for $W\ge72N$. The $64nN$ bound holds with all ordered pairs included. |

## Minimum

| Manuscript | Lean proof |
| --- | --- |
| [Equation (8) and Lemma 5](paper.pdf#page=9) | [Split](../lean/TreeCounts/Split.lean) proves **split_iff**, a statement about sums on complementary sets. The link to disconnected realizations uses Hakimi’s theorem. [Super](../lean/TreeCounts/Super.lean) gives **superincreasing** after exclusion of a label, and **large_card** for degrees above $r/2$. |
| [Theorem 6](paper.pdf#page=10) and equation (9) | [Tangency](../lean/TreeCounts/Tangency.lean) gives strictness at a determinant midpoint. [Minimum](../lean/TreeCounts/Minimum.lean) proves **no_perturbation**, the obstruction to a bounded integral symmetric perturbation with row sums zero. **transfer** gives the polynomial inequality for the reduced quadrilateral. |
| [Theorem 8, ideal triples](paper.pdf#page=19) | [Gap](../lean/TreeCounts/Gap.lean) proves **triple_weight** at the degrees of a weighted triangle and **triple_gap** for the ideal degree table. When the mean number of targets is one and the numbers vary, the product is at least $21/16$. |

The bisection and bit bounds, sharpness families, deduction of the support structure, dynamic programming and its running times, the connected variant and both complexity reductions are arguments in the manuscript. The Lean statements about ideal triples concern the exact table before degree perturbations.

## Exact checks

[Verification](../checks/verify.py) enumerates nondecreasing positive degree lists of order $2$ to $8$ up to the bounds in **small_lists**. It completes matrix rows subject to the residual degree criterion. Bareiss elimination computes a cofactor. Prüfer words give an independent weighted count through order five. The tests compare the split algorithm with attainable zeros and the branch and triangle recurrence with the global minimum when positive. They check the support restrictions, the residual cycles after reserving a spanning tree, the simplex formula and the unicyclic spectrum. **support_sharpness** compares the stated witnesses with the recurrence and all realizations of the lists on page 11.

Further tests use rational centres, the two-hub examples at $t=2,3$, the assignment determinant and separating threshold in the maximum reduction, and the triple penalty and scale inequalities for the connected minimum. The numerical instances illustrate the reductions. They do not establish hardness.
