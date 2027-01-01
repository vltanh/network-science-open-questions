module

public import ReceiverTest.CellGrad

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

namespace Mass

variable (w : Mass)

lemma third_raw (u v : ℝ) :
    w.raw R₃ u v = w.change u v - w.mean u v - w.raw (· ^ 2) u v / 2 := by
  simp only [change,mean,raw,id_eq,R₃,R₂]
  ring

lemma transport_formula (u v : ℝ) :
    2*(Real.log (w.Z u v) - w.mean u v) - w.var u v =
      2*logR (w.change u v) - (w.change u v - w.mean u v)*(w.change u v + w.mean u v) +
      2*w.raw R₃ u v := by
  rw [w.third_raw]
  unfold logR Z var
  ring

end Mass

namespace Box

variable {c C q x y b u v r : ℝ} (h : Box c C q x y b)

include h

lemma poisson_formula (u v : ℝ) :
    2*(logPart x y b u v - (poissonPart x u + poissonPart y v)) -
      (curvature x y b u v - (x*u^2 + y*v^2)) =
    2*logR (h.mass.change u v) -
      (h.mass.change u v - h.mass.mean u v)*(h.mass.change u v + h.mass.mean u v) +
      2*((h.mass.a-x)*R₃ u + (h.mass.b-y)*R₃ v + h.mass.m*R₃ (u+v)) := by
  have hid : 2*(poissonPart x u + poissonPart y v) - (x*u^2 + y*v^2) =
      2*(x*R₃ u + y*R₃ v) := by
    unfold poissonPart R₃ R₂ R₁
    ring
  rw [h.part_eq,h.curvature_eq]
  have h' := h.mass.transport_formula u v
  unfold Mass.raw at h'
  linear_combination h' - hid

lemma logarithm_bound (d : Dir u v r) :
    |logR (h.mass.change u v)| ≤ 38263752 * (K C)^4 * q^2 * r^3 := by
  have hd : 1/9 ≤ 1 + h.mass.change u v := h.mass.Z_lower d
  have hr := d.nonneg
  have hk := h.Kpos
  calc
    _ ≤ 9*|h.mass.change u v|^3 := logR_bound hd
    _ ≤ 9*(K C*q*(162*r))^3 := by gcongr;exact h.change_order d
    _ = (38263752 * (K C)^3*q^2*r^3)*q := by ring
    _ ≤ (38263752 * (K C)^3*q^2*r^3)*K C :=
      mul_le_mul_of_nonneg_left h.qK (by positivity)
    _ = _ := by ring

lemma product_bound (d : Dir u v r) :
    |(h.mass.change u v - h.mass.mean u v)*(h.mass.change u v + h.mass.mean u v)| ≤
      53136 * (K C)^2 * q^2 * r^3 := by
  have h₁ := (h.mass.error_le d).trans
    (mul_le_mul_of_nonneg_right h.active_upper (by positivity))
  have h₂ := plus (h.change_order d) (h.mean_order d)
  exact (times h₁ h₂).trans_eq (by ring)

lemma raw_remainder (d : Dir u v r) :
    |(h.mass.a-x)*R₃ u + (h.mass.b-y)*R₃ v + h.mass.m*R₃ (u+v)| ≤
      (1296*(K C)^2 + 648*K C) * q^2 * r^3 := by
  exact (plus (plus (times h.a_error (small₃ d.left d.hr))
    (times h.b_error (small₃ d.right d.hr)))
    (mul_bounds h.mass.hm h.mutual_upper (small₃ d.both d.hr))).trans_eq (by ring)

lemma transport_bound (d : Dir u v r) :
    |2*(logPart x y b u v - (poissonPart x u + poissonPart y v)) -
      (curvature x y b u v - (x*u^2 + y*v^2))| ≤
      (76527504*(K C)^4 + 55728*(K C)^2 + 1296*K C)*q^2*r^3 := by
  rw [h.poisson_formula]
  exact (plus (minus (weight_abs (by norm_num : (0:ℝ) ≤ 2) (h.logarithm_bound d))
    (h.product_bound d)) (weight_abs (by norm_num : (0:ℝ) ≤ 2) (h.raw_remainder d))).trans_eq
    (by ring)

end Box

end

end ReceiverTest.Dense.Cell
