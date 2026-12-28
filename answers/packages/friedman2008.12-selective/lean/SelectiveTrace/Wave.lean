module

public import SelectiveTrace.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SelectiveTrace

/-- Compute the polynomials at lengths one and two. See `lem:initial`. -/
theorem initial (a b : ℝ) (h : a ≠ b) :
    wave a b 0 = a+b ∧ wave a b 1 = (a+b)^2-(a*b+1) := by
  unfold wave
  constructor
  · apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    ring
  · apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    ring

/-- Verify the recurrence after length two. See `lem:recurrence`. -/
theorem recurrence (a b : ℝ) (k : ℕ) :
    wave a b (k+2) = (a+b)*wave a b (k+1) - a*b*wave a b k := by
  simp only [wave, pow_add, pow_one, div_eq_mul_inv]
  ring

/-- Apply a finite difference to a geometric sequence. See `lem:shift`. -/
theorem shiftPower (q a : ℝ) (p k : ℕ) :
    (∑ i : Fin (p+1), weight q p i * a^(k+i.val)) = a^k*(a-q)^p := by
  rw [sub_eq_add_neg, add_pow, mul_sum, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [weight, pow_add]
  ring

/-- Evaluate the shifted nonbacktracking polynomial. See `thm:wave`. -/
theorem shiftWave (q a b : ℝ) (p k : ℕ) :
    (∑ i : Fin (p+1), weight q p i * wave a b (k+i.val)) =
      ((a^2-1)*a^k*(a-q)^p - (b^2-1)*b^k*(b-q)^p)/(a-b) := by
  calc
    _ = ((a^2-1) * (∑ i : Fin (p+1), weight q p i * a^(k+i.val)) -
         (b^2-1) * (∑ i : Fin (p+1), weight q p i * b^(k+i.val))) / (a-b) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_div]
      refine sum_congr rfl fun i _ => ?_
      unfold wave
      ring
    _ = _ := by
      rw [shiftPower, shiftPower]
      ring

/-- Bound a difference with one dominant power. See `lem:separation`. -/
theorem separation (u v a b L D : ℝ) (k : ℕ)
    (hu : 0 < L) (hv : 0 ≤ D) (ha : L ≤ |u|) (hb : |v| ≤ D)
    (ht : 2*D*|b|^k ≤ L*|a|^k) :
    L*|a|^k/2 ≤ |u*a^k-v*b^k| := by
  have hx := abs_sub_abs_le_abs_sub (u*a^k) (v*b^k)
  rw [abs_mul, abs_mul, abs_pow, abs_pow] at hx
  have hu' := mul_le_mul ha le_rfl (pow_nonneg (abs_nonneg a) k) (hu.le.trans ha)
  have hv' := mul_le_mul hb le_rfl (pow_nonneg (abs_nonneg b) k) hv
  linarith

end SelectiveTrace
