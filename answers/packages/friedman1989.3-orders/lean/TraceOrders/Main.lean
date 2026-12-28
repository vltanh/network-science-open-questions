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

/-- Absorb a coefficient prefactor under either of two upper bounds. See `lem:uniform`. -/
theorem uniformBound (r q i n k : ℕ) (a b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) * (q : ℝ)^(r-i) ≤ 1)
    (hc : (b^(4*r) * (q : ℝ)^(2*r-i) ≤ 1 ∧ a^2 ≤ (n : ℝ)^i) ∨ a ≤ (k : ℝ)^i) :
    a * b^k * (n : ℝ)^(r-i) ≤ max ((k : ℝ)^r) ((n : ℝ)^r / s^k) := by
  let y := (n:ℝ)^r / s^k
  let z := max ((k:ℝ)^r) y
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 1 ≤ z := (one_le_pow₀ hk').trans (le_max_left _ _)
  have hz' := zero_le_one.trans hz
  rcases hc with ⟨ht, hn⟩ | hl
  · rw [show 4*r = 2*(2*r) by omega] at ht
    have hx := absorption (2*r) q i n (2*k) b s (by omega) (by omega) hb hs hq ht
    refine le_of_pow_le_pow_left₀ (show (2:ℕ) ≠ 0 by omega) hz' ?_
    calc
      _ = a^2 * (b^k * (n:ℝ)^(r-i))^2 := by ring
      _ ≤ (n:ℝ)^i * (b^k * (n:ℝ)^(r-i))^2 := by gcongr
      _ = b^(2*k) * (n:ℝ)^(2*r-i) := by
        rw [show 2*r-i = i+2*(r-i) by omega, pow_add, pow_mul, pow_mul]
        ring
      _ ≤ max 1 ((n:ℝ)^(2*r) / s^(2*k)) := hx
      _ = max 1 (y^2) := by unfold y; rw [div_pow, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ z^2 := max_le (one_le_pow₀ hz) (pow_le_pow_left₀ hy (le_max_right _ _) _)
  · have h1 : a^(2*r) ≤ z^(2*i) := by
      calc
        _ ≤ ((k:ℝ)^i)^(2*r) := pow_le_pow_left₀ ha hl _
        _ = ((k:ℝ)^r)^(2*i) := by simp only [← pow_mul]; ring
        _ ≤ z^(2*i) := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
    have h2 : (b^k * (n : ℝ)^(r-i))^(2*r) ≤ y^(2*(r-i)) := by
      unfold y
      rw [div_pow, le_div_iff₀ (by positivity)]
      have ht := pow_le_one₀ (n := k) (by positivity : 0 ≤ b^(2*r) * (q:ℝ)^(r-i)) h
      calc
        _ = (b^(2*r) * (q:ℝ)^(r-i))^k * ((n:ℝ)^r)^(2*(r-i)) := by
          rw [← hq, mul_pow, mul_pow]
          simp only [← pow_mul]
          ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ht
    refine le_of_pow_le_pow_left₀ (show 2*r ≠ 0 by omega) hz' ?_
    rw [mul_assoc, mul_pow]
    exact (mul_le_mul h1 (h2.trans (pow_le_pow_left₀ hy (le_max_right _ _) _))
      (by positivity) (by positivity)).trans_eq (by rw [← pow_add, show 2*i+2*(r-i)=2*r by omega])

end TraceOrders
