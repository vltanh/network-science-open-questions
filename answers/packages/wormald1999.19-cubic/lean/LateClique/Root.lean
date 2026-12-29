module

public import LateClique.Stage

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique


open Real

variable {x c h z : ℝ}

def rootBase (c : ℝ) (r : ℕ) (x : ℝ) := 1 - c * poisson r x

def increment (c : ℝ) (r : ℕ) (x : ℝ) := rootBase c (r-1) x / rootBase c r x - 1

def root (c : ℝ) (r : ℕ) (x : ℝ) := √(rootBase c r x)

lemma rootBase_bound (hc : 0 < c) (hx : 0 ≤ x) (r : ℕ) :
    1-c ≤ rootBase c r x ∧ rootBase c r x ≤ 1 := by
  unfold rootBase
  constructor
  · linarith [mul_le_mul_of_nonneg_left (poisson_le r hx) hc.le]
  linarith [mul_nonneg hc.le (poisson_nonneg r hx)]

lemma rootBase_pos (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    0 < rootBase c r x := lt_of_lt_of_le (by linarith) (rootBase_bound hc hx _).1

lemma increment_bound (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    0 ≤ increment c r x ∧ increment c r x ≤ 1 := by
  have h := rootBase_pos hc hc' hx r
  unfold increment
  constructor
  · rw [sub_nonneg,le_div_iff₀ h,one_mul]
    unfold rootBase
    linarith [mul_le_mul_of_nonneg_left (poisson_mono r hx) hc.le]
  rw [sub_le_iff_le_add,div_le_iff₀ h]
  linarith [(rootBase_bound hc hx (r-1)).2,(rootBase_bound hc hx r).1]

lemma root_pos (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    0 < root c r x := Real.sqrt_pos.mpr (rootBase_pos hc hc' hx r)

lemma increment_id (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    rootBase c r x * increment c r x =
      c * (poisson r x-poisson (r-1) x) := by
  have h := rootBase_pos hc hc' hx r
  rw [increment,mul_sub,mul_div_cancel₀ _ h.ne']
  unfold rootBase
  ring

lemma root_prev (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    root c (r-1) x = root c r x * √(1 + increment c r x) := by
  have h := rootBase_pos hc hc' hx r
  unfold root
  rw [← Real.sqrt_mul h.le,increment,add_sub_cancel,mul_div_cancel₀ _ h.ne']

lemma root_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(1+a)*√(1+b) ≤ 1 + (a+b)/2 := by
  nlinarith [sq_nonneg (√(1+a)-√(1+b)),Real.sq_sqrt (by positivity : 0 ≤ 1+a),
    Real.sq_sqrt (by positivity : 0 ≤ 1+b)]

lemma shift_estimate (hz : 0 ≤ z) (hz' : z ≤ 1/10) (hs : h = z+4*z^2) :
    z + z^2/4 ≤ 1-exp (-h) := by
  have hh : 0 ≤ h := by rw [hs]; positivity
  have h1 : 1+h ≤ exp h := by linarith [Real.add_one_le_exp h]
  rw [Real.exp_neg]
  have h2 : (exp h)⁻¹ ≤ (1+h)⁻¹ := one_div_le_one_div_of_le (by positivity) h1 |>
    (by simpa only [one_div] using ·)
  have h3 : z+z^2/4 ≤ 1-(1+h)⁻¹ := by
    have h4 : h ≤ 2*z := by nlinarith
    have h5 : z+z^2/4 ≤ 3*z/2 := by nlinarith
    have h6 : (z+z^2/4)*h ≤ (3*z/2)*(2*z) :=
      mul_le_mul h5 h4 hh (by positivity)
    field_simp
    linarith [sq_nonneg z]
  linarith

lemma root_move (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hz' : z ≤ 1/10) (hs : h = z+4*z^2) (r : ℕ) :
    root c r x * (1 + z/2 * increment c r x) ≤ root c r (x+h) := by
  have hh : 0 ≤ h := by rw [hs]; positivity
  obtain ⟨hs0,hs1⟩ := increment_bound hc hc' hx r
  have h0 := rootBase_pos hc hc' hx r
  have h1 : (1 + z/2 * increment c r x)^2 ≤ 1 + (1-exp (-h))*increment c r x := by
    have h2 : (increment c r x)^2 ≤ increment c r x := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg z),
      mul_le_mul_of_nonneg_right (shift_estimate hz hz' hs) hs0]
  have h3 : rootBase c r x * (1 + z/2 * increment c r x)^2 ≤ rootBase c r (x+h) := by
    refine le_trans (mul_le_mul_of_nonneg_left h1 h0.le) ?_
    rw [mul_add,mul_one,mul_left_comm _ _ (increment _ _ _),increment_id hc hc' hx]
    unfold rootBase
    linarith [mul_le_mul_of_nonneg_left (poisson_upper_step r hx hh) hc.le]
  have h4 := Real.sqrt_le_sqrt h3
  rw [Real.sqrt_mul h0.le, Real.sqrt_sq (by positivity)] at h4
  exact h4

lemma root_upper (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    root c r x ≤ exp (-c * poisson r x/2) := by
  have hs := Real.sq_sqrt (rootBase_pos hc hc' hx r).le
  have h1 : exp (-c * poisson r x/2)^2 = exp (-c * poisson r x) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  unfold root
  unfold rootBase at *
  nlinarith [Real.add_one_le_exp (-c * poisson r x),Real.exp_pos (-c * poisson r x/2)]

lemma root_lower (hc : 0 < c) (hc' : c ≤ 1/2) (hx : 0 ≤ x) (r : ℕ) :
    exp (-c * poisson r x/(2*(1-c))) ≤ root c r x := by
  have h := rootBase_pos hc hc' hx r
  have hb := (rootBase_bound hc hx r).1
  have h1 : 0 < 1-c := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hl
  have h2 : (rootBase c r x)⁻¹ - 1 ≤ c * poisson r x / (1-c) := by
    have h3 : (rootBase c r x)⁻¹ - 1 = c * poisson r x / rootBase c r x := by
      field_simp
      unfold rootBase
      ring
    rw [h3]
    exact div_le_div_of_nonneg_left (mul_nonneg hc.le (poisson_nonneg r hx)) h1 hb
  have hs := Real.sq_sqrt h.le
  let y := -c * poisson r x / (2*(1-c))
  have h3 : exp y ^2 ≤ rootBase c r x := by
    rw [sq,← Real.exp_add,← Real.le_log_iff_exp_le h]
    unfold y
    have he : -c * poisson r x/(2*(1-c)) + -c * poisson r x/(2*(1-c)) =
        -(c * poisson r x/(1-c)) := by field_simp; ring
    rw [he]
    linarith
  change exp y ≤ √(rootBase c r x)
  nlinarith [Real.sqrt_nonneg (rootBase c r x)]

end LateClique
