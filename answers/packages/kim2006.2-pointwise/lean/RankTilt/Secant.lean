module

public import RankTilt.ShortRange

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {m q t : ℕ} {L α γ : ℝ}

theorem secant_nonneg (hL : 1 ≤ L) (hγ : 0 < γ) : 0 ≤ secantCost L γ := by
  have : 0 ≤ L := by linarith
  unfold secantCost
  positivity

private theorem log_ratio {x D a : ℝ} (hL : 1 ≤ L) (hγ : 0 < γ) (hx : x < 1)
    (h : -Real.log (1-x) ≤ L) (hD : γ/4 ≤ D) (hd : D ≤ 1)
    (ha : 0 ≤ a) (he : D-(1-x) ≤ a) :
    -Real.log (1-x) ≤ -Real.log D + secantCost L γ*a := by
  have hp := sub_pos.mpr hx
  have hD' : 0 < D := by linarith
  by_cases h₀ : a ≤ D/2
  · have hh := Real.log_le_sub_one_of_pos (div_pos hD' hp)
    rw [Real.log_div hD'.ne' hp.ne'] at hh
    have hb : D/(1-x) - 1 ≤ secantCost L γ*a := by
      rw [sub_le_iff_le_add,div_le_iff₀ hp]
      have hc : 1 ≤ secantCost L γ*(1-x) := by
        rw [secantCost,div_mul_eq_mul_div,le_div_iff₀ hγ]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hc ha]
    linarith
  have hb : L ≤ secantCost L γ*a := by
    rw [secantCost,div_mul_eq_mul_div,le_div_iff₀ hγ]
    nlinarith
  linarith [Real.log_nonpos hD'.le hd]

theorem upper_secant {x y b w : ℝ} (hL : 1 ≤ L) (hγ : 0 < γ)
    (ha : α ≤ 1/2) (hy : y ∈ Set.Icc (0:ℝ) α)
    (hb : 0 ≤ b) (hu : γ/2 ≤ 1-b) (hw : 0 ≤ w)
    (hx : x < 1) (h : -Real.log (1-x) ≤ L) (he : x ≤ y+b+w) :
    -Real.log (1-x) ≤ gain y + -Real.log (1-b) + secantCost L γ*(α*b+w) := by
  have h₁ : 0 < 1-y := by linarith [hy.2]
  have h₂ : 0 < 1-b := by linarith
  have h₃ : γ/4 ≤ (1-y)*(1-b) := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-y by linarith [hy.2]) h₂.le]
  have h₄ : (1-y)*(1-b) ≤ 1 := by nlinarith [mul_nonneg hy.1 h₂.le]
  have h₅ : 0 ≤ α*b+w := add_nonneg (mul_nonneg (hy.1.trans hy.2) hb) hw
  have h₆ : (1-y)*(1-b)-(1-x) ≤ α*b+w := by
    nlinarith [mul_le_mul_of_nonneg_right hy.2 hb]
  have hh := log_ratio hL hγ hx h h₃ h₄ h₅ h₆
  rw [Real.log_mul h₁.ne' h₂.ne',neg_add] at hh
  rw [gain,ite_eq_left (by linarith [hy.2])]
  exact hh

def insideRatio (q t : ℕ) := ((q:ℝ)/t)^2

theorem inside_nonneg (q t : ℕ) : 0 ≤ insideRatio q t := sq_nonneg _

theorem inside_lt (ht : q < t) : insideRatio q t < 1 := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  have hh := (div_lt_one hp).mpr (Nat.cast_lt.mpr ht)
  unfold insideRatio
  nlinarith [show (0:ℝ) ≤ (q:ℝ)/t by positivity]

theorem inside_gap (ht : q < t) (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (he : γ*q ≤ (t:ℝ)-q) :
    γ/2 ≤ 1-insideRatio q t := by
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ht)
  have h₁ : (q:ℝ) < t := Nat.cast_lt.mpr ht
  have h₂ : (q:ℝ)/t ≤ 1 := (div_le_one hp).mpr h₁.le
  have h₃ : (q:ℝ)/t ≤ 1-γ/2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hγ.2 (sub_nonneg.mpr h₁.le)]
  unfold insideRatio
  nlinarith [show (0:ℝ) ≤ (q:ℝ)/t by positivity]

theorem inside_tail (hq : 0 < q) (m : ℕ) :
    ∑ t ∈ Ioc q m, insideRatio q t ≤ q := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have he (t) : insideRatio q t = (q:ℝ)^2*(1/(t:ℝ)^2) := by
    rw [insideRatio,div_pow,mul_one_div]
  simp only [he,←mul_sum]
  exact (mul_le_mul_of_nonneg_left (reciprocal_tail hq m) (sq_nonneg _)).trans_eq
    (by field_simp)

theorem inside_exp (q m : ℕ) : Real.exp (∑ t ∈ Ioc q m, -Real.log (1-insideRatio q t)) =
    innerProduct m q := by
  rw [Real.exp_sum]
  refine prod_congr rfl (fun t ht => ?_)
  rw [Real.exp_neg,Real.exp_log (sub_pos.mpr (inside_lt (mem_Ioc.mp ht).1))]
  rfl

end RankTilt
