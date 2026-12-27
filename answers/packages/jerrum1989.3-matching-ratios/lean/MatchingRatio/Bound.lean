module

public import MatchingRatio.Pivot

@[expose] public section

open Matrix Finset

namespace MatchingRatio.Linear

variable {I : Type*} [DecidableEq I] [Fintype I]

theorem cramer_value (M : Matrix I I ℤ) (m : I) (x : I → ℝ) :
    ∑ j, (M.adjugate m j : ℝ) * value (M j) x = M.det * x m := by
  simp only [value,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,← Int.cast_mul,← Int.cast_sum,← Matrix.mul_apply,adjugate_mul]
  simp [Matrix.one_apply]

def degree (q : ℕ) := q * 2 ^ (q - 1)

variable {A : Finset (I → ℤ)} {δ : ℝ} {m : I} {x : I → ℝ}

theorem lp_bound (p : 0 ≤ δ) (f : Feasible A δ x) (b : Blocked A m)
    (c : ∀ a ∈ A, Comparison a) :
    x m ≤ degree (Fintype.card I) * δ := by
  obtain ⟨M,y,d,_,top,h⟩ := saturate f b univ
  have e (j : I) := h j (mem_univ j)
  have w := compare_cofactor M (fun j => c _ (e j).1) m
  have u : (1 : ℝ) ≤ |(M.det : ℝ)| := by exact_mod_cast (show 1 ≤ |M.det| by have := abs_pos.mpr d; omega)
  calc
    x m ≤ y m := top
    _ ≤ |y m| := le_abs_self _
    _ ≤ |(M.det : ℝ)| * |y m| := le_mul_of_one_le_left (abs_nonneg _) u
    _ = |∑ j, (M.adjugate m j : ℝ) * value (M j) y| := by rw [cramer_value,abs_mul]
    _ ≤ ∑ _ : I, (2 : ℝ) ^ (Fintype.card I - 1) * δ := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro j _
      rw [abs_mul,(e j).2,abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast w j) p
    _ = _ := by simp [degree,mul_assoc]

end MatchingRatio.Linear
