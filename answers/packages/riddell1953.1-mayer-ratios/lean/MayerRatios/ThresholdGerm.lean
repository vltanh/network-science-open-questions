module

public import MayerRatios.ThresholdLaw
public import MayerRatios.GapDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {τ : Measure ℝ} {q D : ℝ → ℝ}

/-- The kernel integral with the reversed activity variable. -/
def stieltjes (a : ℝ) (D : ℝ → ℝ) (x : ℝ) :=
  (∫ y in Set.Icc 0 (Real.pi/a), D y / (1-x*D y)) / Real.pi

def residue (a : ℝ) (G : ℂ → ℂ) (D : ℝ → ℝ) :=
  ∀ᶠ z : ℝ in 𝓝[>] (0:ℝ), ∀ P : ℝ, 0 < P → (P:ℂ) = z * G (-P) →
    (∫ y in Set.Icc 0 (Real.pi / a), D y / (1 + z*D y)) =
      Real.pi * (G (-P) / (1 + (z:ℂ)*deriv G (-P))).re

lemma germ_identity (ht : Thresholds a τ)
    (he : ∀ᶠ x in 𝓝[<] (0:ℝ), q x = -physicalPressure (thresholdGas τ) (Real.log (-x))) :
    ∀ᶠ x in 𝓝[<] (0:ℝ), q x < 0 ∧ (q x : ℂ) = x*F τ (q x) := by
  filter_upwards [he,self_mem_nhdsWithin] with x hx hx'
  have hp := threshold_pressure ht (Real.log (-x))
  dsimp only at hp
  rw [Real.exp_log (neg_pos.mpr hx')] at hp
  constructor
  · rw [hx]
    exact neg_lt_zero.mpr hp.1
  rw [hx,Complex.ofReal_neg]
  simpa only [Complex.ofReal_neg,neg_mul,neg_neg] using congrArg Neg.neg hp.2

lemma germ_deriv (ht : Thresholds a τ) {x : ℝ} (hx : x < 0) (ha : AnalyticAt ℝ q x)
    (he : ∀ᶠ t in 𝓝 x, (q t:ℂ) = t * F τ (q t)) :
    deriv q x = (F τ (q x) / (1 + ((-x:ℝ):ℂ)*deriv (F τ) (q x))).re := by
  let f := fun y : ℝ => (F τ y).re
  have hf : HasDerivAt f (dF τ (q x)).re (q x) := (derivative_threshold ht _).real_of_complex
  have hd := ((hasDerivAt_id' x).mul (hf.comp x ha.differentiableAt.hasDerivAt))
  have hh := hd.congr_of_eventuallyEq (f₁ := q) (by
    filter_upwards [he] with t ht'
    have h := congrArg Complex.re ht'
    simpa [f,Complex.mul_re] using h)
  have hn := (positive_threshold ht (q x)).2
  have hg : 0 < 1 + (-x)*(dF τ (q x)).re := by
    have h₁ := neg_pos.mpr hx
    positivity
  have hu : deriv q x = (F τ (q x)).re / (1 + (-x)*(dF τ (q x)).re) := by
    rw [eq_div_iff hg.ne']
    have h := hh.deriv
    simp only [f,Function.comp_apply] at h
    linarith only [h]
  rw [hu,(derivative_threshold ht _).deriv,(threshold_real τ _).1,(threshold_real τ _).2,
    Complex.ofReal_re,Complex.ofReal_re,← Complex.ofReal_mul,← Complex.ofReal_one,
    ← Complex.ofReal_add,← Complex.ofReal_div,Complex.ofReal_re]

lemma stieltjes_germ (ht : Thresholds a τ) (ha : AnalyticAt ℝ q 0)
    (he : ∀ᶠ x in 𝓝[<] (0:ℝ), q x = -physicalPressure (thresholdGas τ) (Real.log (-x)))
    (hr : residue a (F τ) D) :
    ∀ᶠ x in 𝓝[<] (0:ℝ), deriv q x = stieltjes a D x := by
  have hg := germ_identity ht he
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_neg.continuousWithinAt
      (x := (0:ℝ)) (s := Set.Iio 0)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact neg_pos.mpr hx
  unfold residue at hr
  filter_upwards [self_mem_nhdsWithin,(eventually_nhdsWithin_iff.mp hg).eventually_nhds.filter_mono
    nhdsWithin_le_nhds,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hg,hn.eventually hr] with x hx h hx' hq hp
  have hd := germ_deriv (q := q) ht hx hx' (by
    filter_upwards [h,isOpen_Iio.eventually_mem hx] with y hy hy' using (hy hy').2)
  have hu := hp (-q x) (neg_pos.mpr hq.1) (by
    rw [Complex.ofReal_neg,Complex.ofReal_neg,neg_neg,neg_mul]
    exact congrArg Neg.neg hq.2)
  simp only [Complex.ofReal_neg,neg_neg,neg_mul,← sub_eq_add_neg] at hu hd
  rw [hd,stieltjes,hu,mul_div_cancel_left₀ _ Real.pi_pos.ne']

end
end MayerRatios.Threshold
