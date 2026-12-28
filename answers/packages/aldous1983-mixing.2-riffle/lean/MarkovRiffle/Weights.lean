module

public import MarkovRiffle.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace MarkovRiffle

lemma wt_nonneg (r : ℝ) : 0 ≤ weight r := by
  unfold weight
  positivity

lemma wt_dec {r q : ℝ} (hr : 0 < r) (h : r ≤ q) : weight q ≤ weight r := by
  unfold weight
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul (pow_le_pow_left₀ hr.le h 2) (Real.sqrt_le_sqrt h)
      (Real.sqrt_nonneg _) (sq_nonneg q))

lemma wt_one {r : ℝ} (h : 1 ≤ r) : weight r ≤ 1 := by
  simpa [weight] using wt_dec (show (0:ℝ) < 1 by norm_num) h

lemma wt_half {r q : ℝ} (hr : 0 < r) (h : 49 * r ≤ 100 * q) :
    weight q ≤ 6 * weight r := by
  have hq : 0 < q := by linarith
  have v : 7 * Real.sqrt r ≤ 10 * Real.sqrt q := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hq.le]
    linarith
  have w := mul_le_mul (pow_le_pow_left₀ (by positivity) h 2) v
    (by positivity) (by positivity)
  unfold weight
  field_simp
  linarith [show 0 ≤ q ^ 2 * Real.sqrt q by positivity]

lemma wt_large {r : ℝ} (hr : 1 ≤ r) :
    r ≤ weight r * r ^ 4 := by
  have h : 0 < r := by linarith
  have v : Real.sqrt r ≤ r := by
    apply (Real.sqrt_le_left h.le).mpr
    nlinarith
  unfold weight
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left v (sq_nonneg r)]

lemma rare {r l : ℝ} (hr : 1 ≤ r)
    (h : ¬ (49 * r ≤ 100 * l ∧ 100 * l ≤ 51 * r)) :
    r ^ 8 ≤ 100 ^ 8 * (l - r / 2) ^ 8 := by
  have t : r ≤ |100 * (l - r / 2)| := by
    rw [le_abs]
    by_cases hh : 49 * r ≤ 100 * l
    · left
      have := not_and.mp h hh
      linarith
    · right
      linarith
  have u := pow_le_pow_left₀ (by linarith) t 8
  rw [← show 2 * 4 = 8 from rfl, pow_mul, pow_mul, sq_abs, ← pow_mul, ← pow_mul, mul_pow] at u
  exact u

lemma split_sq (x s : ℝ) : x ^ 2 ≤ (13 / 50) * s ^ 2 + 26 * (x - s / 2) ^ 2 := by
  nlinarith [sq_nonneg (5 * x - 13 / 5 * s)]

lemma wt_split {r l x s B m : ℝ} (hr : 1 ≤ r) (hm : r + 1 ≤ m)
    (hl : 1 ≤ l) (hlr : l ≤ r) (hb : 0 ≤ B) (hx : x ^ 2 ≤ r * B) :
    (weight l + weight (m - l)) * x ^ 2 ≤
      13 / 50 * (6 * weight r + weight (m - r)) * s ^ 2 +
      312 * weight r * (x - s / 2) ^ 2 +
      (2 * 100 ^ 8 * weight r * B / r ^ 4) * (l - r / 2) ^ 8 := by
  have hr' : 0 < r := by linarith
  have wr := wt_nonneg r
  have wm := wt_nonneg (m - r)
  have w := add_nonneg (wt_nonneg l) (wt_nonneg (m - l))
  by_cases h : 49 * r ≤ 100 * l ∧ 100 * l ≤ 51 * r
  · have w1 := wt_half hr' h.1
    have w2 := wt_half hr' (show 49 * r ≤ 100 * (m - l) by linarith [h.2])
    have w3 := wt_dec (show 0 < m - r by linarith) (show m - r ≤ m - l by linarith)
    apply le_add_of_le_of_nonneg _ (by positivity)
    have a := mul_le_mul_of_nonneg_right (add_le_add w1 w3) (sq_nonneg s)
    have b := mul_le_mul_of_nonneg_right (add_le_add w1 w2) (sq_nonneg (x - s / 2))
    linarith [mul_le_mul_of_nonneg_left (split_sq x s) w]
  · apply le_add_of_nonneg_of_le (by positivity)
    have a : (weight l + weight (m - l)) * x ^ 2 ≤ 2 * (r * B) :=
      mul_le_mul (by linarith [wt_one hl, wt_one (show 1 ≤ m - l by linarith)])
        hx (sq_nonneg _) (by norm_num)
    refine a.trans ?_
    have u := mul_le_mul_of_nonneg_right (wt_large hr) (show 0 ≤ 2 * B * r ^ 4 by positivity)
    have v := mul_le_mul_of_nonneg_left (rare hr h) (show 0 ≤ 2 * weight r * B by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

end MarkovRiffle
