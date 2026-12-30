module

public import Quilt.Geometry

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace Quilt


private lemma weightedIdentity (n : ℕ) :
    (∑ i ∈ range n, (3/4:ℝ)^i * ((i:ℝ)+1)) + (3/4:ℝ)^n * (16 + 4*n) = 16 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, pow_succ, Nat.cast_succ]
    linarith only [ih]

/-- Cost of the geometrically discounted levels. See `lem:weights`. -/
theorem weightedLevels (h : ℕ) :
    ∑ i ∈ range (h+1), (3/4:ℝ)^i * ((i:ℝ)+1) ≤ 16 := by
  have h₀ : 0 ≤ (3/4:ℝ)^(h+1) * (16 + 4*((h+1:ℕ):ℝ)) := by positivity
  linarith only [weightedIdentity (h+1), h₀]

/-- A discounted spread bound and lower bounds on the remaining levels imply the full cost. See `thm:tails`. -/
theorem tailLower (h : ℕ) (w : ℕ → ℝ) (A W : ℝ)
    (ha : 0 < A)
    (ht : ∀ i ≤ h, w i + A * ((h:ℝ)-i)^2 ≤ W)
    (hw : 33 * A * ((h:ℝ)+1) ≤ ∑ i ∈ range (h+1), (3/4:ℝ)^i * w i) :
    A * ((h:ℝ)+1)^2 ≤ W := by
  by_contra! hsmall
  have hl : (∑ i ∈ range (h+1), (3/4:ℝ)^i * w i) ≤
      ∑ i ∈ range (h+1), (2*A*((h:ℝ)+1)) * ((3/4:ℝ)^i * ((i:ℝ)+1)) := by
    refine sum_le_sum fun i hi => ?_
    have hit := ht i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hi' : w i ≤ (2*A*((h:ℝ)+1)) * ((i:ℝ)+1) := by
      linarith only [hit, hsmall, mul_nonneg ha.le (sq_nonneg ((i:ℝ)+1))]
    linarith only [mul_le_mul_of_nonneg_left hi' (by positivity : 0 ≤ (3/4:ℝ)^i)]
  rw [← mul_sum] at hl
  have hp : 0 < 2*A*((h:ℝ)+1) := by positivity
  linarith only [hl, hw, hp, mul_le_mul_of_nonneg_left (weightedLevels h) hp.le]

end Quilt
