module

public import MayerRatios.SectorTieAtom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace MayerRatios.Sector.Tie

open Filter Topology MeasureTheory Threshold.Curve
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {s : ℂ} {x C : ℝ}

lemma majorant (ht : Thresholds 1 τ) (hs : x ≤ s.re) : ‖kernel τ s‖ ≤ base τ x := by
  unfold kernel Threshold.F base
  refine norm_integral_le_of_norm_le (finite_integral ht (by fun_prop)) ?_
  filter_upwards [ht.bounds] with t h
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,Complex.neg_re,mul_comm]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hs) (zero_le_one.trans h.1))

private lemma phase (b t : ℝ) (s : ℂ) :
    Real.exp (-s.re*t) - s.im^2/2 * ((t-b)^2 * Real.exp (-s.re*t)) ≤
      (Complex.exp (axis (b*s.im) + (t:ℂ)*(-s))).re := by
  have he : (axis (b*s.im) + (t:ℂ)*(-s)).re = -s.re*t := by
    simp [axis,Complex.mul_re,mul_comm]
  have hi : (axis (b*s.im) + (t:ℂ)*(-s)).im = (b-t)*s.im := by
    simp [axis,Complex.mul_im,sub_eq_add_neg,add_mul]
  rw [Complex.exp_re,he,hi]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    Real.one_sub_sq_div_two_le_cos (Real.exp_pos _).le)
  ring

/-- Centering the phase controls the loss in modulus by a second moment. -/
lemma phase_loss (ht : Thresholds 1 τ) (s : ℂ) (b : ℝ) :
    base τ s.re - ‖kernel τ s‖ ≤ s.im^2/2 * moment τ s.re b := by
  rw [sub_le_comm]
  calc
    base τ s.re - s.im^2/2 * moment τ s.re b ≤
        (Complex.exp (axis (b*s.im)) * kernel τ s).re := by
      rw [base,moment,← integral_const_mul,
        ← integral_sub (finite_integral ht (by fun_prop)) (finite_integral ht (by fun_prop)),
        kernel,twist,integrate_re ht (by unfold axis; fun_prop)]
      exact integral_mono (finite_integral ht (by fun_prop))
        (finite_integral ht (by unfold axis; fun_prop)) (fun t => phase b t s)
    _ ≤ ‖Complex.exp (axis (b*s.im)) * kernel τ s‖ := Complex.re_le_norm _
    _ = ‖kernel τ s‖ := by simp [Complex.norm_exp,axis]

private lemma squared {A D v n r : ℝ} (ha : 0 ≤ A) (hn : 0 ≤ n)
    (hv : 0 ≤ v) (hd : A*D ≤ C*n) (hl : n-r ≤ v/2 * D) :
    A * (n^2 - r^2) ≤ C*v*n^2 := by
  calc
    A * (n^2 - r^2) ≤ A * (2*n*(n-r)) :=
      mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (n-r)]) ha
    _ ≤ A * (2*n*(v/2 * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) ha
    _ = v*n * (A*D) := by ring
    _ ≤ v*n * (C*n) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = C*v*n^2 := by ring

lemma modulus (ht : Thresholds 1 τ) (s : ℂ)
    (hb : ∃ b, (1+s.re^2) * moment τ s.re b ≤ C * base τ s.re) :
    (1+s.re^2) * ((base τ s.re)^2 - ‖kernel τ s‖^2) ≤ C*s.im^2*(base τ s.re)^2 := by
  obtain ⟨b,hb⟩ := hb
  exact squared (by positivity) (base_pos ht _).le (sq_nonneg _) hb (phase_loss ht s b)

end
end MayerRatios.Sector.Tie
