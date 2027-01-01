module

public import ReceiverTest.CellBox
public import ReceiverTest.CellCentered

@[expose] public section

namespace ReceiverTest.Dense.Cell

open Finset Score
open scoped Classical

noncomputable section

namespace Box

variable {c C q x y b : ℝ} (h : Box c C q x y b)

lemma arc_eq : h.mass.arc = arcProb x y b := by
  change b*x*y/denom x y b + x/denom x y b = _
  rw [← add_div]
  unfold arcProb denom
  ring

lemma rev_eq : h.mass.rev = arcProb y x b := by
  change b*x*y/denom x y b + y/denom x y b = _
  rw [← add_div]
  unfold arcProb denom
  ring

lemma mu_eq : h.mass.m = muProb x y b := rfl

lemma Z_eq (u v : ℝ) :
    h.mass.Z u v = denom (tilt x u) (tilt y v) b / denom x y b := by
  rw [h.mass.Z_formula,Real.exp_add]
  change b*x*y/denom x y b * (Real.exp u * Real.exp v) +
    x/denom x y b * Real.exp u + y/denom x y b * Real.exp v + 1/denom x y b = _
  unfold denom tilt
  ring

lemma mean_eq (u v : ℝ) :
    h.mass.mean u v = arcProb x y b * u + arcProb y x b * v := by
  rw [h.mass.mean_formula,h.arc_eq,h.rev_eq]

lemma part_eq (u v : ℝ) :
    logPart x y b u v = Real.log (h.mass.Z u v) - h.mass.mean u v := by
  rw [h.mean_eq,h.Z_eq,Real.log_div (h.dtilt u v).ne' h.dpos.ne']
  rfl

lemma curvature_eq (u v : ℝ) :
    curvature x y b u v = h.mass.var u v := by
  rw [h.mass.var_formula,h.arc_eq,h.rev_eq,h.mu_eq]
  rfl

lemma third_eq (u v : ℝ) :
    third x y b u v = h.mass.center (· ^ 3) u v := by
  simp only [third,Fintype.sum_prod_type,Fintype.sum_bool,dyadWeight,Bool.false_eq_true,
    ↓reduceIte,Mass.center,h.mean_eq]
  unfold mass muProb denom
  ring

lemma slope_eq (u v : ℝ) :
    slope x y b u v = h.mass.a*u + h.mass.m*(u+v) - h.mass.arc*h.mass.mean u v := by
  rw [slope,← h.arc_eq,← h.rev_eq,← h.mu_eq,h.mass.mean_formula]
  unfold Mass.arc
  ring

lemma mu_slope_eq (u v : ℝ) :
    muSlope x y b u v = h.mass.m * ((u+v) - h.mass.mean u v) := by
  rw [muSlope,h.mean_eq,h.mu_eq]
  ring

lemma tilt_arc (u v : ℝ) :
    h.mass.Z u v * arcProb (tilt x u) (tilt y v) b =
      h.mass.a * Real.exp u + h.mass.m * Real.exp (u+v) := by
  rw [h.Z_eq,Real.exp_add]
  change denom (tilt x u) (tilt y v) b / denom x y b *
    (tilt x u * (1+b*tilt y v)/denom (tilt x u) (tilt y v) b) =
    x / denom x y b * Real.exp u + b*x*y/denom x y b * (Real.exp u * Real.exp v)
  have hZ := h.dtilt u v
  have hd := h.dpos
  field_simp
  unfold tilt
  ring

lemma tilt_mutual (u v : ℝ) :
    h.mass.Z u v * muProb (tilt x u) (tilt y v) b =
      h.mass.m * Real.exp (u+v) := by
  rw [h.Z_eq,h.mu_eq,Real.exp_add]
  have hZ := h.dtilt u v
  have hd := h.dpos
  unfold muProb
  field_simp
  unfold tilt
  ring

lemma grad_eq (u v : ℝ) :
    h.mass.Z u v * grad x y b u v =
      h.mass.a * R₁ u + h.mass.m * R₁ (u+v) - h.mass.arc * h.mass.change u v := by
  rw [grad,mul_sub,h.tilt_arc,← h.arc_eq]
  unfold Mass.Z Mass.arc R₁
  ring

lemma mu_grad_eq (u v : ℝ) :
    h.mass.Z u v * muGrad x y b u v =
      h.mass.m * (R₁ (u+v) - h.mass.change u v) := by
  rw [muGrad,mul_sub,h.tilt_mutual,← h.mu_eq]
  unfold Mass.Z R₁
  ring

include h in
lemma cubic_bound {u v r : ℝ} (d : Dir u v r) :
    |2*logPart x y b u v - curvature x y b u v - third x y b u v/3| ≤
      220320 * K C * q * r^4 := by
  rw [h.part_eq,h.curvature_eq,h.third_eq]
  refine (h.mass.centered_cubic d).trans ?_
  rw [mul_assoc 220320 (K C) q]
  gcongr
  exact h.active_upper

end Box

end

end ReceiverTest.Dense.Cell
