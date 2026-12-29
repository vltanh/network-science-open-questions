module

public import RankTilt.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type}

/-- Bound a product of perturbations by controlling every squarefree moment. See `lem:product`. -/
theorem product {V I : Type} [Fintype V] (s : Finset I)
    (w : V → ℝ) (y : I → V → ℝ) (a : I → ℝ)
    (h : ∀ u ∈ s.powerset, ∑ v, w v * ∏ i ∈ u, y i v ≤ ∏ i ∈ u, a i) :
    ∑ v, w v * ∏ i ∈ s, (1 + y i v) ≤ ∏ i ∈ s, (1 + a i) := by
  simp only [prod_one_add, mul_sum]
  rw [sum_comm]
  exact sum_le_sum h

/-- Antisymmetrize a test changing sign under each swap. See `lem:difference`. -/
theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by
  have hs' := Equiv.sum_comp σ (fun x => F x * w x)
  have ht' := Equiv.sum_comp τ (fun x => F x * w x)
  have hb := Equiv.sum_comp (τ.trans σ) (fun x => F x * w x)
  simp only [Equiv.trans_apply, hs, ht, neg_neg, neg_mul, sum_neg_distrib] at hs' ht' hb
  simp only [mixed, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  linarith

/-- An exponential increment is controlled by its upper endpoint. See `lem:increment`. -/
theorem increment (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by
  obtain rfl | h := h.eq_or_lt
  · simp
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, add_sub_cancel] at h₁
  linarith

end RankTilt
