module

public import TraceOrders.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

/-- Count the label and free segment choices at the larger of their growth rates. See `lem:segments`. -/
theorem freeSegments (q β H : ℝ) (k e : ℕ) (he : 2*e ≤ k)
    (hq : 0 ≤ q) (hb : 0 ≤ β) (hB : β ≤ H) (hQ : q ≤ H^2) :
    q^e * β^(k-2*e) ≤ H^k := by
  have hH := hb.trans hB
  calc
    _ ≤ (H^2)^e * H^(k-2*e) := by gcongr
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le he]

/-- The exceptional two-loop root falls strictly between the critical powers. See `lem:loops`. -/
theorem loopRates (x : ℝ) (hx : 2 < x) (h : x^3 - x^2 - x - 3 = 0) :
    21/10 < x ∧ x < 11/5 ∧ 3^4 < x^6 ∧ x^4 < 3^3 := by
  have hl : 21/10 < x := by
    by_contra! hx'
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x^2 + 11/10*x + 131/100 by
      have : 0 < x := by linarith
      positivity)]
  have hu : x < 11/5 := by
    by_contra! hx'
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') (show 0 ≤ x^2 + 6/5*x + 41/25 by
      have : 0 < x := by linarith
      positivity)]
  refine ⟨hl, hu, ?_, ?_⟩
  · exact lt_trans (b := (21/10 : ℝ)^6) (by norm_num)
      (pow_lt_pow_left₀ hl (by norm_num) (by decide))
  · exact lt_trans (b := (11/5 : ℝ)^4)
      (pow_lt_pow_left₀ hu (by linarith) (by decide)) (by norm_num)

/-- Conjugating prefixes give a geometric multiplier at every finite cutoff. See `lem:tails`. -/
theorem tailSum (q s : ℝ) (hs : 0 < s) (hq : q < s^2) (n : ℕ) :
    1 + ∑ j ∈ range n, (q-1) / s^2 * (q / s^2)^j =
      (s^2 - 1 - (q-1) * (q / s^2)^n) / (s^2 - q) := by
  have hd : 0 < s^2 - q := sub_pos.mpr hq
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, pow_zero]
    field_simp
    ring
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ih, pow_succ (q/s^2) n]
    generalize (q/s^2)^n = x
    field_simp
    ring

end TraceOrders
