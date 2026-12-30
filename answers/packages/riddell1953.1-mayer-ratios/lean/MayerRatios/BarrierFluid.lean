module

public import MayerRatios.ThresholdLawAnalytic
public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold

/-- A nearest-neighbour fluid specified by a threshold distribution.
The gap transform has numerator β. -/
structure Fluid where
  τ : Measure ℝ
  law : Thresholds 1 τ
  f : Space 1 → ℝ
  β : ℂ → ℂ
  interaction : f = thresholdGas τ
  numerator : ∀ s, β s = F τ (-s)

namespace Fluid

def ofLaw {τ : Measure ℝ} (ht : Thresholds 1 τ) : Fluid :=
  ⟨τ,ht,thresholdGas τ,fun s => F τ (-s),rfl,fun _ => rfl⟩

variable (κ : Fluid)

def H (z s : ℂ) := s - z * κ.β s

def Leads (z s : ℂ) : Prop :=
  κ.H z s = 0 ∧ deriv (κ.H z) s ≠ 0 ∧
    ∀ t, κ.H z t = 0 → t ≠ s → t.re < s.re

def Z (L : ℝ) := gasSum κ.f (Set.Icc 0 (fun _ => L))

def Laplace : Prop :=
  ∀ z : ℂ, Continuous (fun L : ℝ => κ.Z L z) ∧
    ∀ s : ℂ, ‖z‖ < s.re →
      let g := fun L : ℝ => Complex.exp (-s*L) * (κ.Z L z - 1)
      IntegrableOn g (Set.Ici 0) ∧ (∫ L in Set.Ici 0, g L) = z / (s * κ.H z s)

def major (x : ℝ) := (κ.β x).re

@[simp] lemma at_zero : κ.β 0 = 1 := by
  let := κ.law.law
  simp [κ.numerator,F]

lemma deriv_at (s : ℂ) : HasDerivAt κ.β (-dF κ.τ (-s)) s := by
  rw [show κ.β = fun u => F κ.τ (-u) by funext; exact κ.numerator _]
  simpa only [mul_neg,mul_one,Function.comp_def] using!
    (derivative_threshold κ.law (-s)).comp s (hasDerivAt_id' s).neg

lemma analytic (s : ℂ) : AnalyticAt ℂ κ.β s :=
  (show Differentiable ℂ κ.β from fun w => (κ.deriv_at w).differentiableAt).analyticAt _

lemma real_value (x : ℝ) : κ.β x = (κ.major x : ℂ) := by
  refine Complex.ext rfl ?_
  rw [κ.numerator,← Complex.ofReal_neg,(threshold_real _ _).1]
  simp

lemma major_eq (x : ℝ) : κ.major x = ∫ t, Real.exp (t*(-x)) ∂κ.τ := by
  rw [major,κ.numerator,← Complex.ofReal_neg,(threshold_real _ _).1,Complex.ofReal_re]

lemma major_int (x : ℝ) : Integrable (fun t => Real.exp (t*(-x))) κ.τ := by
  simpa only [← Complex.ofReal_mul,← Complex.ofReal_exp,RCLike.re_to_complex,
    Complex.ofReal_re] using (integrable_threshold κ.law ((-x:ℝ):ℂ)).1.re

lemma major_pos (x : ℝ) : 0 < κ.major x := by
  rw [major,κ.numerator,← Complex.ofReal_neg]
  exact (positive_threshold κ.law _).1

lemma major_anti : Antitone κ.major := by
  intro x y h
  rw [major_eq, major_eq]
  refine integral_mono_ae (κ.major_int y) (κ.major_int x) ?_
  filter_upwards [κ.law.bounds] with t ht
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg h)
    (zero_le_one.trans ht.1))

lemma norm (s : ℂ) : ‖κ.β s‖ ≤ κ.major s.re := by
  rw [κ.numerator,major_eq,F]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Complex.norm_exp,Complex.mul_re]

lemma bound {s : ℂ} {d : ℝ} (hs : d ≤ s.re) : ‖κ.β s‖ ≤ Real.exp (2*|d|) := by
  let := κ.law.law
  refine (κ.norm s).trans ((κ.major_anti hs).trans ?_)
  rw [κ.major_eq]
  have hu : (∫ t, Real.exp (t*(-d)) ∂κ.τ) ≤ ∫ _t, Real.exp (2*|d|) ∂κ.τ := by
    refine integral_mono_ae (κ.major_int d) (integrable_const _) ?_
    filter_upwards [κ.law.bounds] with t ht
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (neg_le_abs d) (zero_le_one.trans ht.1)).trans
      (mul_le_mul_of_nonneg_right (by simpa using ht.2) (abs_nonneg _)))
  simpa using hu

lemma derivative_negative (x : ℝ) : (deriv κ.β x).re < 0 := by
  rw [(κ.deriv_at x).deriv,← Complex.ofReal_neg,Complex.neg_re]
  exact neg_neg_of_pos (positive_threshold κ.law _).2

lemma continuous_equation : Continuous (fun w : ℂ × ℂ => κ.H w.1 w.2) :=
  continuous_snd.sub (continuous_fst.mul
    ((continuous_iff_continuousAt.mpr fun s => (κ.analytic s).continuousAt).comp continuous_snd))

end Fluid

end
end MayerRatios.Barrier
