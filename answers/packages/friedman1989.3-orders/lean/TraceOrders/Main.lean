module

public import TraceOrders.Cores
public import TraceOrders.Necessary
public import TraceOrders.Sufficient

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

/-- The aggregate estimate is equivalent to the exact rate test and the constant profiles. See `thm:sharp`. -/
theorem sharp (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (P : ℕ → Polynomial ℝ) (w b : ℕ → ℝ)
    (hr : 0 < r) (hq : 1 < q) (hs : 0 < s) (he : s^2 = (q : ℝ))
    (hc : 0 ≤ C) (hT : Taylor r T A C h)
    (hb : ∀ i < r, 0 ≤ b i) (hdecay : ∀ i < r, b i < 1)
    (hRate : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k - w i| ≤ C * (k : ℝ)^h * b i ^ k)
    (hDetect : ∀ i < r, Detects q (A i) (w i) (b i)) :
    Fits r s T P ↔ ∀ i < r, P i = Polynomial.C (w i) ∧
      b i ^ (2*r) * (q : ℝ)^(r-i) ≤ 1 := by
  constructor
  · intro hP i hi
    refine necessary r q i s C (w i) (b i) h T A P hi hq he hT hP ?_ (hDetect i hi)
    have hlim := (tendsto_pow_const_mul_const_pow_of_lt_one h
      (hb i hi) (hdecay i hi)).const_mul C
    rw [mul_zero] at hlim
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [Real.norm_eq_abs, ← mul_assoc]
    exact hRate i hi k hk
  · intro hfits
    refine sufficient r q s C h T A P b hr hs he hc hT hb ?_ (fun i hi => (hfits i hi).2)
    intro i hi k hk
    rw [values, (hfits i hi).1, Polynomial.eval_C]
    exact hRate i hi k hk

/-- Rewrite the test by clearing positive powers of the alphabet growth rate. See `lem:criterion`. -/
theorem criterion (q r i : ℕ) (x : ℝ) (hq : 0 < q) (hi : i ≤ r) :
    (x / (q : ℝ))^(2*r) * (q : ℝ)^(r-i) ≤ 1 ↔ x^(2*r) ≤ (q : ℝ)^(r+i) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul,
    show (q:ℝ)^(2*r) = (q:ℝ)^(r+i) * (q:ℝ)^(r-i) by
      rw [← pow_add, show r+i+(r-i) = 2*r by omega]]
  exact mul_le_mul_iff_left₀ (pow_pos hq' (r-i))

end TraceOrders
