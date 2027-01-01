module

public import ReceiverTest.CellBridge

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

variable {x y A B : ℝ}

lemma weight_abs (hx : 0 ≤ x) (hy : |y| ≤ B) : |x*y| ≤ x*B := by
  rw [abs_mul,abs_of_nonneg hx]
  exact mul_le_mul_of_nonneg_left hy hx

lemma times (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma plus (hx : |x| ≤ A) (hy : |y| ≤ B) : |x+y| ≤ A+B :=
  (abs_add_le _ _).trans (add_le_add hx hy)

lemma minus (hx : |x| ≤ A) (hy : |y| ≤ B) : |x-y| ≤ A+B :=
  (abs_sub _ _).trans (add_le_add hx hy)

lemma mul_bounds (hx : 0 ≤ x) (hx' : x ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B :=
  times (by rwa [abs_of_nonneg hx]) hy

namespace Mass

variable (w : Mass) {u v r : ℝ}

/-- A tilted first moment divided by the common normalizer. -/
lemma gradient_bound (d : Dir u v r) {p G T X Y : ℝ} (hp : 0 ≤ p)
    (hg : w.Z u v * G = X - p*w.change u v) (ht : T = Y - p*w.mean u v)
    (hx : |X-Y| ≤ p * (324*r^2)) (hy : |Y| ≤ p*(2*r)) :
    |G-T| ≤ 11664*p*r^2 := by
  have ht' : |T| ≤ p*(4*r) := by
    rw [ht]
    exact (minus hy (weight_abs hp (w.mean_small d))).trans_eq (by ring)
  have h : w.Z u v*(G-T) = X-Y - p*(w.change u v-w.mean u v) - T*w.change u v := by
    rw [mul_sub,hg,ht,Mass.Z]
    ring
  have h' := minus (minus hx (weight_abs hp (w.error_small d)))
    (times ht' (w.change_small d))
  rw [← h] at h'
  exact (w.unscale d h').trans_eq (by ring)

end Mass

namespace Box

variable {c C q x y b u v r : ℝ} (h : Box c C q x y b)

include h

lemma gradient_bound (d : Dir u v r) :
    |grad x y b u v - slope x y b u v| ≤ 11664*K C*q*r^2 := by
  refine (h.mass.gradient_bound d h.mass.arc_nonneg (h.grad_eq u v) (h.slope_eq u v) ?_ ?_).trans ?_
  · have h' := plus (weight_abs h.mass.ha (small₂ d.left d.hr))
      (weight_abs h.mass.hm (small₂ d.both d.hr))
    have hid : h.mass.a * R₁ u + h.mass.m * R₁ (u+v) - (h.mass.a*u+h.mass.m*(u+v)) =
        h.mass.a * R₂ u + h.mass.m * R₂ (u+v) := by unfold R₂;ring
    rw [hid]
    exact h'.trans_eq (by unfold Mass.arc;ring)
  · exact (plus (weight_abs h.mass.ha d.left) (weight_abs h.mass.hm d.both)).trans_eq
      (by unfold Mass.arc;ring)
  rw [mul_assoc 11664 (K C) q]
  gcongr
  exact h.arc_upper

lemma mu_error_bound (d : Dir u v r) :
    |muGrad x y b u v - muSlope x y b u v| ≤ 11664*K C*q^2*r^2 := by
  have hg := h.mu_grad_eq u v
  rw [mul_sub] at hg
  have ht := h.mu_slope_eq u v
  rw [mul_sub] at ht
  refine (h.mass.gradient_bound d h.mass.hm hg ht ?_ (weight_abs h.mass.hm d.both)).trans ?_
  · rw [← mul_sub]
    exact weight_abs h.mass.hm (small₂ d.both d.hr)
  rw [mul_assoc 11664 (K C) (q^2)]
  gcongr
  exact h.mutual_upper

lemma mean_order (d : Dir u v r) : |h.mass.mean u v| ≤ (K C*q)*(2*r) := by
  have := d.nonneg
  exact (h.mass.mean_le d).trans (mul_le_mul_of_nonneg_right h.active_upper (by positivity))

lemma change_order (d : Dir u v r) : |h.mass.change u v| ≤ (K C*q)*(162*r) := by
  have := d.nonneg
  exact (h.mass.change_le d).trans (mul_le_mul_of_nonneg_right h.active_upper (by positivity))

lemma score_bound (d : Dir u v r) :
    |slope x y b u v - x*u| ≤ (3*(K C)^2 + 2*K C)*q^2*r := by
  have hid : slope x y b u v - x*u =
      (h.mass.a-x)*u + h.mass.m*(u+v) - h.mass.arc * h.mass.mean u v := by
    rw [h.slope_eq];ring
  rw [hid]
  exact (minus (plus (times h.a_error d.hu) (mul_bounds h.mass.hm h.mutual_upper d.both))
    (mul_bounds h.mass.arc_nonneg h.arc_upper (h.mean_order d))).trans_eq (by ring)

lemma cross_bound (d : Dir u v r) :
    |muSlope x y b u v - b*x*y*(u+v)| ≤ 4*(K C)^2*q^3*r := by
  have hid : muSlope x y b u v - b*x*y*(u+v) =
      (h.mass.m-b*x*y)*(u+v) - h.mass.m*h.mass.mean u v := by
    rw [h.mu_slope_eq];ring
  rw [hid]
  exact (minus (times h.m_error d.both)
    (mul_bounds h.mass.hm h.mutual_upper (h.mean_order d))).trans_eq (by ring)

lemma poisson_bound (d : Dir u v r) :
    |grad x y b u v - poissonGrad x u| ≤ (239112*(K C)^2 + 1458*K C)*q^2*r := by
  have hid : h.mass.Z u v * (grad x y b u v - poissonGrad x u) =
      (h.mass.a-x)*R₁ u + h.mass.m*R₁ (u+v) - h.mass.arc*h.mass.change u v -
        x*R₁ u*h.mass.change u v := by
    rw [mul_sub,h.grad_eq]
    unfold Mass.Z poissonGrad R₁
    ring
  have hu := small₁ d.left d.hr
  have hw := h.change_order d
  have hb := minus (minus (plus (times h.a_error hu)
    (mul_bounds h.mass.hm h.mutual_upper (small₁ d.both d.hr)))
    (mul_bounds h.mass.arc_nonneg h.arc_upper hw))
    (times (mul_bounds h.xpos.le h.xK hu) (hw.trans
      (mul_le_mul_of_nonneg_left (show 162*r ≤ 162 by linarith [d.hr])
        (h.xpos.le.trans h.xK))))
  rw [← hid] at hb
  exact (h.mass.unscale d hb).trans_eq (by ring)

end Box

end

end ReceiverTest.Dense.Cell
