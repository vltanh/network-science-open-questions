module

public import ReceiverTest.CellWeights

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

structure Box (c C q x y b : ℝ) : Prop where
  hc : 0 < c
  hC : 1 ≤ C
  hq : 0 < q
  hqC : q ≤ C
  hcx : c*q ≤ x
  hx : x ≤ C*q
  hcy : c*q ≤ y
  hy : y ≤ C*q
  hcb : c ≤ b
  hb : b ≤ C

def K (C : ℝ) := 1+2*C+C^3+C^4

namespace Box

variable {c C q x y b : ℝ} (h : Box c C q x y b)

include h

lemma Cpos : 0 < C := zero_lt_one.trans_le h.hC
lemma xpos : 0 < x := (mul_pos h.hc h.hq).trans_le h.hcx
lemma ypos : 0 < y := (mul_pos h.hc h.hq).trans_le h.hcy
lemma bpos : 0 < b := h.hc.trans_le h.hcb

lemma dlarge : 1 ≤ denom x y b := by
  unfold denom
  linarith [h.xpos,h.ypos,mul_pos (mul_pos h.bpos h.xpos) h.ypos]

lemma dpos : 0 < denom x y b := zero_lt_one.trans_le h.dlarge

lemma dtilt (u v : ℝ) : 0 < denom (tilt x u) (tilt y v) b := by
  have := h.xpos
  have := h.ypos
  have := h.bpos
  unfold denom tilt
  positivity

def mass : Mass where
  m := muProb x y b
  a := x/denom x y b
  b := y/denom x y b
  o := 1/denom x y b
  hm := (div_pos (mul_pos (mul_pos h.bpos h.xpos) h.ypos) h.dpos).le
  ha := (div_pos h.xpos h.dpos).le
  hb := (div_pos h.ypos h.dpos).le
  ho := (div_pos one_pos h.dpos).le
  total := by
    rw [muProb,← add_div,← add_div,← add_div]
    exact (div_eq_one_iff_eq h.dpos.ne').mpr (by unfold denom;ring)

lemma Kpos : 0 < K C := by
  have := h.Cpos
  unfold K
  positivity

lemma Klarge : C ≤ K C := by
  have hC := h.Cpos
  unfold K
  linarith [show 0 ≤ C^3 by positivity,show 0 ≤ C^4 by positivity]

lemma qK : q ≤ K C := h.hqC.trans h.Klarge

lemma xK : x ≤ K C*q := h.hx.trans (mul_le_mul_of_nonneg_right h.Klarge h.hq.le)
lemma yK : y ≤ K C*q := h.hy.trans (mul_le_mul_of_nonneg_right h.Klarge h.hq.le)

lemma prod_upper : b*x*y ≤ C^3*q^2 := by
  have := h.Cpos
  have := h.xpos
  have := h.ypos
  have := h.bpos
  have := h.hq
  calc
    _ ≤ C*(C*q)*(C*q) := by gcongr <;> first | exact h.hb | exact h.hx | exact h.hy
    _ = _ := by ring

lemma prod_K : b*x*y ≤ K C*q^2 := by
  have := h.Cpos
  exact h.prod_upper.trans (mul_le_mul_of_nonneg_right
    (show C^3 ≤ K C by unfold K;linarith [show 0 ≤ C^4 by positivity]) (sq_nonneg _))

lemma active_upper : h.mass.active ≤ K C*q := by
  have hC := h.Cpos
  have hq := h.hq
  have hx := h.xpos
  have hy := h.ypos
  have hb := h.bpos
  have h₀ : b*x*y ≤ C^4*q := by
    calc
      _ ≤ C^3*q^2 := h.prod_upper
      _ = C^3*q*q := by ring
      _ ≤ C^3*q*C := mul_le_mul_of_nonneg_left h.hqC (by positivity)
      _ = _ := by ring
  change b*x*y/denom x y b + x/denom x y b + y/denom x y b ≤ _
  rw [← add_div,← add_div]
  refine (div_le_self (by positivity) h.dlarge).trans ?_
  unfold K
  linarith [h.hx,h.hy,show 0 ≤ C^3*q by positivity]

lemma mutual_upper : h.mass.m ≤ K C*q^2 :=
  (div_le_self (mul_nonneg (mul_nonneg h.bpos.le h.xpos.le) h.ypos.le) h.dlarge).trans h.prod_K

lemma active_formula : h.mass.active = 1-1/denom x y b := by
  exact eq_sub_of_add_eq h.mass.total

lemma coeff_error {t : ℝ} (ht : 0 ≤ t) :
    |t/denom x y b - t| = t * h.mass.active := by
  have hle := div_le_self ht h.dlarge
  rw [h.active_formula,abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

lemma a_error : |h.mass.a - x| ≤ K C ^ 2 * q^2 := by
  change |x / denom x y b - x| ≤ _
  rw [h.coeff_error h.xpos.le,← mul_pow,pow_two]
  exact mul_le_mul h.xK h.active_upper h.mass.active_nonneg (h.xpos.le.trans h.xK)

lemma b_error : |h.mass.b - y| ≤ K C ^ 2 * q^2 := by
  change |y / denom x y b - y| ≤ _
  rw [h.coeff_error h.ypos.le,← mul_pow,pow_two]
  exact mul_le_mul h.yK h.active_upper h.mass.active_nonneg (h.ypos.le.trans h.yK)

lemma m_error : |h.mass.m - b*x*y| ≤ K C ^ 2 * q^3 := by
  change |b*x*y / denom x y b - b*x*y| ≤ _
  have hpos := mul_nonneg (mul_nonneg h.bpos.le h.xpos.le) h.ypos.le
  rw [h.coeff_error hpos]
  exact (mul_le_mul h.prod_K h.active_upper h.mass.active_nonneg
    (hpos.trans h.prod_K)).trans_eq (by ring)

lemma arc_upper : h.mass.arc ≤ K C*q := h.mass.arc_le.trans h.active_upper

end Box

end

end ReceiverTest.Dense.Cell
