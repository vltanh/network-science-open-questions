module

public import LabelShift.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelShift

variable {V : Type}

variable {Ω E : Type} [Fintype Ω]

private theorem exchange (M : Moves Ω E) (e : E) (f : Ω → ℝ) :
    cost (M.go e) f = ∑ x, f x * jump (M.go e) f x := by
  have he := Equiv.sum_comp (M.go e) (fun x => f x * jump (M.go e) f x)
  apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  rw [mul_two]
  conv => rhs; rhs; rw [← he]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [jump, M.undo]
  ring

/-- The occupied-edge block contributes the second proposal. See `lem:split`. -/
theorem split {Ω E : Type} [Fintype Ω] [Fintype E] (M : Moves Ω E)
    (w : E → ℝ) (f : Ω → ℝ) :
    term M w (fun k => k) f = form M.go w f + term M w double f := by
  unfold term form
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [exchange M, ← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  have hc := M.cap e x
  have h : M.count e x = 0 ∨ M.count e x = 1 ∨ M.count e x = 2 := by omega
  rcases h with h|h|h
  · simp [h, jump, M.idle e x h]
  · norm_num [h, double]
  · norm_num [h, double]
    ring

/-- The independent move cost at collisions dominates ordinary interchange. See `lem:collision`. -/
theorem collision {Ω E : Type} [Fintype Ω] [Fintype E] (M : Moves Ω E)
    (w : E → ℝ) (f : Ω → ℝ) (hw : ∀ e, 0 ≤ w e) :
    form M.go w f ≤ tensor M w f := by
  unfold form tensor
  apply sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left _ (hw e)
  let g := fun x => if M.count e x = 2 then 2 * f x ^ 2 else f x * jump (M.go e) f x
  have h (x : Ω) : jump (M.go e) f x ^ 2 ≤ g x + g (M.go e x) := by
    simp only [g, M.stable, jump, M.undo]
    split_ifs
    · nlinarith only [sq_nonneg (f x + f (M.go e x))]
    · exact le_of_eq (by ring)
  have hsum := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, Equiv.sum_comp (M.go e) g] at hsum
  unfold cost
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by rw [mul_two]; exact hsum)

end LabelShift
