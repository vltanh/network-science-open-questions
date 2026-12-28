module

public import TreeDegrees.Reduction

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

private lemma evalShift {a : ℕ} (A : Matrix (Neighbors a) (Neighbors a) ℝ)
    (h : A.IsHermitian) (x : ℝ) :
    (scalar (Neighbors a) x + A).det = ∏ i, (x + h.eigenvalues i) := by
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card (Neighbors a)) (by norm_num : (-1 : ℝ) ≠ 0))
  have hneg : -(scalar (Neighbors a) x + A) = scalar (Neighbors a) (-x) - A := by
    rw [map_neg, sub_eq_add_neg, neg_add]
  rw [← det_neg, hneg, ← Matrix.eval_charpoly, h.charpoly_eq, eval_prod]
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [eval_sub, eval_X, eval_C, RCLike.ofReal_real_eq_id, id_eq]
  ring

/-- The reduced spectrum controls the linear factors of the root polynomial. See `thm:factors`. -/
theorem factors (a b : ℕ) (G : Network a b) (ht : 0 < (trees G).eval 1) :
    ∃ (c : ℝ) (μ : Neighbors a → ℝ) (j : Neighbors a),
      0 < c ∧ (∀ i, 0 ≤ μ i) ∧ μ j = 0 ∧ (∑ i, μ i) ≤ budget G ∧
      trees G = C c * ∏ i, (X + C (μ i)) := by
  have h := boundaryPSD G ht
  let μ := h.isHermitian.eigenvalues
  let c := (lap G).toBlocks₂₂.det
  have hc : 0 < c := (interiorPositive G ht).det_pos
  have hp : trees G = C c * ∏ i, (X + C (μ i)) := by
    apply Polynomial.funext
    intro x
    rw [matrixTree, detReduction G ht, evalShift _ h.isHermitian, eval_mul, eval_C, eval_prod]
    simp only [eval_add, eval_X, eval_C, μ, c]
  have hzero := treesZero G
  rw [hp, eval_mul, eval_C, eval_prod, mul_eq_zero] at hzero
  obtain ⟨j, _, hj⟩ := prod_eq_zero_iff.mp (hzero.resolve_left hc.ne')
  simp only [eval_add, eval_X, eval_C, zero_add] at hj
  refine ⟨c, μ, j, hc, fun i => h.eigenvalues_nonneg i, hj, ?_, hp⟩
  have ht' := traceBound G ht
  rw [h.isHermitian.trace_eq_sum_eigenvalues] at ht'
  exact ht'

end TreeDegrees
