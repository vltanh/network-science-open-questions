module

public import TreeDegrees.Expansion

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

private lemma order (a : ℕ) : Fintype.card (V a 0) = a + 1 := by
  simp [V, Neighbors]

private lemma degree (a : ℕ) (i : V a 0) : ∑ j, (complete a).w i j = a := by
  rw [← add_sum_erase univ _ (mem_univ i), (complete a).loopless, zero_add]
  calc
    _ = ∑ _ ∈ univ.erase i, (1 : ℝ) := by
      apply sum_congr rfl
      intro j hj
      exact ite_eq_right (Ne.symm (mem_erase.mp hj).1)
    _ = a := by simp [card_erase_of_mem]

private lemma cliqueDet (a : ℕ) (x z : ℝ) (hz : z = x + (a + 1 : ℝ)) (hn : z ≠ 0) :
    (grounded (complete a) x).det = x * z ^ a := by
  let u : V a 0 → ℝ := fun _ => -z⁻¹
  let v : V a 0 → ℝ := fun _ => 1
  have he : grounded (complete a) x =
      z • (1 + replicateCol Unit u * replicateRow Unit v) := by
    ext i j
    have hi : mark i = 1 := by
      cases i with
      | inl k => rfl
      | inr k => exact Fin.elim0 k
    rw [grounded, Matrix.add_apply, lap, Matrix.sub_apply, diagonal_apply, degree,
      diagonal_apply, hi, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]
    by_cases h : i = j
    · simp [h, complete, Matrix.mul_apply, u, v]
      field_simp
      linarith
    · simp [h, complete, Matrix.mul_apply, u, v, hn]
  rw [he, det_smul, det_one_add_replicateCol_mul_replicateRow, order]
  have hdot : v ⬝ᵥ u = (a + 1 : ℝ) * (-z⁻¹) := by
    simp only [dotProduct, v, u, one_mul, sum_const, card_univ, order,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hdot, pow_succ, mul_assoc]
  have h : z * (1 + (a + 1 : ℝ) * (-z⁻¹)) = x := by
    field_simp
    linarith
  rw [h, mul_comm]

/-- The complete graph attains the binomial law. See `thm:sharp`. -/
theorem sharp (a : ℕ) :
    trees (complete a) = X * bin a (a + 1) := by
  apply mul_left_cancel₀ (X_add_C_ne_zero (a + 1 : ℝ))
  apply Polynomial.funext
  intro x
  simp only [bin, eval_mul, eval_add, eval_X, eval_C, eval_pow]
  by_cases h : x + (a + 1 : ℝ) = 0
  · rw [h, zero_mul, zero_mul]
  · rw [matrixTree, cliqueDet a x _ rfl h]

end TreeDegrees
