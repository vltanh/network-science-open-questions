module

public import Excess.Defs

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



private theorem mergers (r : ℝ) (hr : 3 ≤ r) :
    5 - 36*(2*r-3)*singles r < 0 := by
  have h₁ : 0 < 6*r-5 := by linarith
  have h₂ : 0 < 6*r-1 := by linarith
  unfold singles
  rw [sub_neg, ← mul_div_assoc, lt_div_iff₀ (mul_pos h₁ h₂)]
  nlinarith [sq_nonneg (r-3)]

/-- Conditional mean increments change sign at excess three. See `lem:drift`. -/
theorem driftSign (m : ℕ → ℝ) (hm : Profile m) :
    (∀ r, r < 3 → 0 < diff m r) ∧ (∀ r, 3 ≤ r → diff m r < 0) := by
  constructor
  · intro r hr
    have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h with rfl | rfl | rfl <;>
      norm_num [diff, hm.zero, hm.one, hm.two, hm.three]
  · intro r hr
    have h := lt_of_le_of_lt (hm.drift r hr) (mergers r (by exact_mod_cast hr))
    by_contra! hn
    exact h.not_ge (mul_nonneg (by positivity) hn)

/-- Excess three maximizes the conditional mean. See `lem:upper`. -/
theorem upper (m : ℕ → ℝ) (hm : Profile m) (r : ℕ) :
    0 ≤ m r ∧ m r ≤ m 3 := by
  constructor
  · by_cases h : r = 0
    · simp [h,hm.zero]
    · exact le_trans zero_le_one (hm.lower r (by omega))
  · by_cases hr : 3 ≤ r
    · induction r, hr using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih =>
        have h := (driftSign m hm).2 k hk
        unfold diff at h
        linarith
    · have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases h with rfl | rfl | rfl <;> norm_num [hm.zero, hm.one, hm.two, hm.three]

end Excess
