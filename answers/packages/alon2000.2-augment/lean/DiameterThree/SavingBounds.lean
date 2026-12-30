module

public import DiameterThree.Optimum
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

namespace Saving

variable {d n m δ c : ℝ}

lemma constant_le_one : 1 / Real.sqrt 8 ≤ 1 :=
  div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg _)

lemma sqrt_le (hd : 21 ≤ d) : Real.sqrt d ≤ d :=
  Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

lemma volume_lower (hd : 21 ≤ d) : 8*d^2 + 3*d < volume d := by
  rw [volume]
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg d)]

lemma gap_le_volume (hd : 21 ≤ d) (hc : c ≤ 1) :
    c * Real.sqrt d ≤ volume d := by
  have h := (mul_le_of_le_one_left (Real.sqrt_nonneg d) hc).trans (sqrt_le hd)
  linarith only [h,volume_lower hd,sq_nonneg d,hd]

/-- Near Moore order the robust bound charges at least one edge per unit of deficit. -/
lemma near (hd : 21 ≤ d) (hm : 0 ≤ m) (hδ : δ ≤ 1) (hc : c ≤ 1)
    (ht : n - volume d ≤ Real.sqrt d)
    (h : n * (n - volume d + c * Real.sqrt d) ≤
      2 * m * ((1+δ)*d^2 + (d+1)*max (n-volume d) 0)) :
    n + c * Real.sqrt d ≤ m + volume d := by
  by_cases a : n + c * Real.sqrt d ≤ volume d
  · linarith
  have hd₀ : 0 < d := by linarith
  have hb := (mul_le_of_le_one_left (Real.sqrt_nonneg d) hc).trans (sqrt_le hd)
  have hlow : 8*d^2 + 2*d < n := by linarith only [a,hb,volume_lower hd]
  have hn : 0 < n := lt_trans (by positivity) hlow
  have hu : 2 * ((1+δ)*d^2 + (d+1)*max (n-volume d) 0) ≤ n := by
    have hx := max_le (ht.trans (sqrt_le hd)) hd₀.le
    linarith only [hlow,sq_nonneg d,mul_le_mul_of_nonneg_right hδ (sq_nonneg d),
      mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ d+1)]
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,mul_le_mul_of_nonneg_left hu hm]

/-- A larger excess is penalized by the quadratic term in the excess estimate. -/
lemma far (hd : 21 ≤ d) (hc : c ≤ 1) (ht : Real.sqrt d ≤ n - volume d)
    (h : (n-volume d)*d^2 ≤
      (n-volume d+4*d)*(m+volume d-n) + 16*d*(n-volume d)) :
    n + c * Real.sqrt d ≤ m + volume d := by
  have hd₀ : 0 < d := by linarith
  have hp := (Real.sqrt_nonneg d).trans ht
  have hb := mul_le_of_le_one_left (Real.sqrt_nonneg d) hc
  have h₁ := mul_le_mul_of_nonneg_left (sqrt_le hd) hp
  have h₂ := mul_le_mul_of_nonneg_left ht hd₀.le
  have h₃ := mul_le_mul_of_nonneg_right hd (mul_nonneg hd₀.le hp)
  have ha : 0 < n-volume d+4*d := by positivity
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,h₁,h₂,h₃,mul_le_mul_of_nonneg_left hb ha.le]

lemma cost {ε : ℝ} (hε : 0 < ε) (hd : 21 ≤ d) (ht : 1 ≤ ε*d) (hm : 0 ≤ m)
    (h : volume d * ((1 / Real.sqrt 8 - ε/2) * Real.sqrt d) ≤
      2 * m * ((1+ε/2)*d^2)) :
    (1 / (2 * Real.sqrt 8) - ε) * d * Real.sqrt d ≤ m := by
  have hd₀ : 0 < d := by linarith
  let r := 1 / Real.sqrt 8
  have he : 1 / (2 * Real.sqrt 8) = r / 2 := by
    unfold r
    rw [mul_comm,div_mul_eq_div_div]
  rw [he]
  by_cases hc : r / 2 ≤ ε
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) hd₀.le) (Real.sqrt_nonneg d)).trans hm
  have hr : r ≤ 1 := constant_le_one
  have hp : 0 ≤ r - ε/2 := by linarith
  have h₁ : 2 * (r/2-ε) * (1+ε/2) ≤ r-ε/2-ε := by
    linarith only [mul_le_mul_of_nonneg_right hr hε.le,sq_nonneg ε]
  have h₂ : (r-ε/2-ε)*d^3 ≤ volume d*(r-ε/2) := by
    rw [volume]
    linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg d),
      mul_le_mul_of_nonneg_right (show r-ε/2 ≤ 1 by linarith) (sq_nonneg d),
      mul_nonneg (by positivity : 0 ≤ d+1) hp]
  have h₃ := (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ d^3)).trans h₂
  change volume d * ((r - ε/2) * Real.sqrt d) ≤ _ at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * ((1+ε/2)*d^2))
  linarith only [h,mul_le_mul_of_nonneg_right h₃ (Real.sqrt_nonneg d)]

end Saving

end DiameterThree
