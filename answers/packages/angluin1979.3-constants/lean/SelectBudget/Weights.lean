module

public import SelectBudget.Stars

@[expose] public section
open Finset
open Real
open scoped Classical
noncomputable section

namespace SelectBudget


private lemma oddBounds (j : ℕ) :
    1 ≤ oddWeight (j+1) ∧ (j:ℝ)+1 ≤ oddWeight (j+1)^2 ∧
      oddWeight (j+1)^2 ≤ 2*(j:ℝ)+1 := by
  induction j with
  | zero => norm_num [oddWeight]
  | succ j ih =>
    obtain ⟨o,l,u⟩ := ih
    rw [oddWeight]
    push_cast
    have hj : 0 ≤ (j:ℝ) := by positivity
    have dp : 0 < 2*(j:ℝ)+2 := by positivity
    refine ⟨(le_div_iff₀ dp).mpr ?_, ?_, ?_⟩
    · nlinarith
    · rw [div_pow, mul_pow]
      apply (le_div_iff₀ (pow_pos dp 2)).mpr
      refine le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _))
      nlinarith
    · rw [div_pow, mul_pow]
      apply (div_le_iff₀ (pow_pos dp 2)).mpr
      refine le_trans (mul_le_mul_of_nonneg_right u (sq_nonneg _)) ?_
      nlinarith

/-- The ordinary and odd coupon weights satisfy the exact drift identity. See `lem:weights`. -/
theorem weights (m : GoalKind) (j : ℕ) :
    1 ≤ weight m (j+1) ∧ weight m (j+1) ≤ rate m j ∧
    rate m j * (weight m (j+1) - weight m j) = weight m (j+1) ∧
    (m = .matching → (j:ℝ)+1 ≤ weight m (j+1)^2 ∧
      weight m (j+1)^2 ≤ 2*(j:ℝ)+1) := by
  cases m with
  | path =>
    simp [weight, rate]
  | matching =>
    obtain ⟨o,l,u⟩ := oddBounds j
    change 1 ≤ oddWeight (j+1) ∧ oddWeight (j+1) ≤ 2*(j:ℝ)+1 ∧
      (2*(j:ℝ)+1)*(oddWeight (j+1) - oddWeight j) = oddWeight (j+1) ∧ _
    refine ⟨o, by nlinarith, ?_, fun _ => ⟨l,u⟩⟩
    cases j with
    | zero => norm_num [oddWeight]
    | succ j =>
      rw [oddWeight]
      push_cast
      field_simp
      ring

end SelectBudget
