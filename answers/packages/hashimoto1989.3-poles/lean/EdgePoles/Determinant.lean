module

public import EdgePoles.Invariant

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgePoles

variable {V : Type}

private theorem oneColumn [Fintype V] [DecidableEq V] (M : Matrix V V ℂ) (i : V)
    (h : ∀ k j, j ≠ i → k ≠ j → M k j = 0) : M.det = ∏ j, M j j := by
  rw [Matrix.det_apply, sum_eq_single (1 : Equiv.Perm V)]
  · simp
  · intro σ _ hσ
    obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
      by_contra! hz
      exact hσ (Equiv.ext hz)
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_cases he : k = i
      · subst k
        exact ⟨σ i, hk, σ.injective.ne hk⟩
      · exact ⟨k, he, hk⟩
    rw [prod_eq_zero (f := fun k => M (σ k) k) (mem_univ j) (h _ _ hji hj), smul_zero]
  · simp

/-- The characteristic polynomial at each pole. See `lem:atpole`. -/
theorem atPole {I : Type} [Fintype I] [DecidableEq I] (w a : I → ℂ) (i : I) :
    (-(sumRank w * Matrix.diagonal a)).charpoly.eval (a i) = residue a w i := by
  let L : Matrix I I ℂ := Matrix.of fun k j =>
    (if k = j then 1 else 0) + if k ≠ i ∧ j = i then 1 else 0
  let H : Matrix I I ℂ := Matrix.of fun k j =>
    if k = i then w j * a j else if k = j then a i - a j else 0
  have hL : L.det = 1 := by
    rw [oneColumn L i (by intro k j hj hk; simp [L, hj, hk])]
    simp [L]
  have hH : H.det = residue a w i := by
    rw [← Matrix.det_transpose H, oneColumn H.transpose i
      (by intro k j hj hk; simp [H, hj, Ne.symm hk]),
      ← mul_prod_erase _ _ (mem_univ i)]
    simp only [Matrix.transpose_apply, residue]
    congr 1
    · simp [H, mul_comm]
    exact prod_congr rfl fun j hj => by simp [H, (mem_erase.mp hj).1]
  rw [Matrix.eval_charpoly]
  have he : Matrix.scalar I (a i) - -(sumRank w * Matrix.diagonal a) = L * H := by
    ext k j
    rw [Matrix.scalar_apply, sub_neg_eq_add, Matrix.add_apply, Matrix.mul_diagonal,
      Matrix.diagonal_apply, Matrix.mul_apply]
    by_cases hki : k = i
    · subst k
      simp [L, sumRank, ite_mul]
      by_cases hij : i = j
      · subst j
        simp [H]
        ring
      · simp [hij, H]
    simp [L, hki, sumRank, add_mul, sum_add_distrib, ite_mul]
    by_cases hkj : k = j
    · subst j
      simp [H, hki]
      ring
    · simp [hkj, H, hki]
  rw [he, Matrix.det_mul, hL, hH, one_mul]

end EdgePoles
