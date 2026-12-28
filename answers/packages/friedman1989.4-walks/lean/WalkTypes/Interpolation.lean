module

public import WalkTypes.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

/-- Vanishing polynomial samples at every positive integer determine the constant term. See `lem:isolate`. -/
theorem isolate (r : ℕ) (X : ℕ → ℕ → ℝ)
    (h : ∀ a : ℕ, 0 < a → Tendsto
      (fun L => ∑ j ∈ range (r+1), X L j * (a : ℝ)^j) atTop (𝓝 0)) :
    Tendsto (fun L => X L 0) atTop (𝓝 0) := by
  induction r generalizing X with
  | zero => simpa using h 1 (by decide)
  | succ r ih =>
    let Y := fun L j => ((2 : ℝ)^(r+1) - 2^j) * X L j
    have hy : ∀ a : ℕ, 0 < a → Tendsto
        (fun L => ∑ j ∈ range (r+1), Y L j * (a : ℝ)^j) atTop (𝓝 0) := by
      intro a ha
      have hh := ((h a ha).const_mul ((2 : ℝ) ^ (r+1))).sub (h (2*a) (by omega))
      rw [mul_zero, sub_zero] at hh
      refine hh.congr fun L => ?_
      simp only [Nat.cast_mul, Nat.cast_ofNat, sum_range_succ _ (r+1), mul_pow]
      rw [mul_add, mul_sum]
      have hl : (2 : ℝ)^(r+1) * (X L (r+1) * (a : ℝ)^(r+1)) =
          X L (r+1) * (2^(r+1) * (a : ℝ)^(r+1)) := by ring
      rw [hl, add_sub_add_right_eq_sub, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold Y
      ring
    have hpos : (0 : ℝ) < 2^(r+1) - 2^(0 : ℕ) :=
      sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
    have ht := (ih Y hy).div_const ((2 : ℝ)^(r+1) - 2^(0 : ℕ))
    rw [zero_div] at ht
    exact ht.congr fun L => mul_div_cancel_left₀ _ hpos.ne'

end WalkTypes
