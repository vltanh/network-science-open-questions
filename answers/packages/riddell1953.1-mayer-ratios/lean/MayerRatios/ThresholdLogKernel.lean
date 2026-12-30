module

public import MayerRatios.ThresholdDefs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Threshold.LogCurve

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ} {z : ℂ}

/-- The slit starts at the negative reciprocal of the maximum. -/
def domain (D : ℝ → ℝ) := {z : ℂ | z.im ≠ 0 ∨ -(D 0)⁻¹ < z.re}

def value (a : ℝ) (D : ℝ → ℝ) (z : ℂ) :=
  (∫ y in Set.Icc 0 (Real.pi/a), Complex.log (1+z*(D y:ℂ))) / Real.pi

lemma isOpen_domain (D : ℝ → ℝ) : IsOpen (domain D) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)

lemma height_pos (ha : 0 < a) (hc : Arc a G u D) : 0 < D 0 := by
  have h := div_pos Real.pi_pos ha
  simpa only [hc.last] using hc.anti (Set.left_mem_Icc.mpr h.le)
    (Set.right_mem_Icc.mpr h.le) h

lemma heights (ha : 0 < a) (hc : Arc a G u D) {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi/a)) :
    0 ≤ D y ∧ D y ≤ D 0 := by
  have h := (div_pos Real.pi_pos ha).le
  exact ⟨hc.last ▸ hc.anti.antitoneOn hy (Set.right_mem_Icc.mpr h) hy.2,
    hc.anti.antitoneOn (Set.left_mem_Icc.mpr h) hy hy.1⟩

lemma nonneg_mem (ha : 0 < a) (hc : Arc a G u D) {x : ℝ} (hx : 0 ≤ x) :
    (x:ℂ) ∈ domain D :=
  Or.inr ((neg_lt_zero.mpr (inv_pos.mpr (height_pos ha hc))).trans_le hx)

/-- The whole integration interval stays in the domain of the principal logarithm. -/
lemma in_slit (ha : 0 < a) (hc : Arc a G u D) (hz : z ∈ domain D)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi/a)) : 1+z*(D y:ℂ) ∈ Complex.slitPlane := by
  obtain ⟨h₁,h₂⟩ := heights ha hc hy
  by_cases he : D y = 0
  · simp [he]
  rw [Complex.mem_slitPlane_iff,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_zero,
    sub_zero,zero_add,zero_add]
  rcases hz with hi|hr
  · exact Or.inr (mul_ne_zero hi he)
  left
  rcases le_total 0 z.re with hp|hp
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp h₁)
  have ht := height_pos ha hc
  have hb := mul_lt_mul_of_pos_right hr ht
  rw [neg_mul,inv_mul_cancel₀ ht.ne'] at hb
  linarith only [hb,mul_le_mul_of_nonpos_left h₂ hp]

lemma log_continuous (ha : 0 < a) (hc : Arc a G u D) (hz : z ∈ domain D) :
    ContinuousOn (fun y => Complex.log (1+z*(D y:ℂ))) (Set.Icc 0 (Real.pi/a)) := by
  refine ContinuousOn.clog ?_ (fun y hy => in_slit ha hc hz hy)
  exact continuousOn_const.add (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn hc.contD))

lemma kernel_continuous (ha : 0 < a) (hc : Arc a G u D) {K : Set ℂ} (hK : K ⊆ domain D) :
    ContinuousOn (fun p : ℂ × ℝ => (D p.2:ℂ)/(1+p.1*(D p.2:ℂ))) (K ×ˢ Set.Icc 0 (Real.pi/a)) := by
  have hm : ContinuousOn (fun p : ℂ × ℝ => (D p.2:ℂ)) (K ×ˢ Set.Icc 0 (Real.pi/a)) :=
    Complex.continuous_ofReal.comp_continuousOn
      (hc.contD.comp continuous_snd.continuousOn (fun _ h => h.2))
  exact hm.div (continuousOn_const.add (continuous_fst.continuousOn.mul hm))
    (fun p hp => Complex.slitPlane_ne_zero (in_slit ha hc (hK hp.1) hp.2))

lemma log_derivative (ha : 0 < a) (hc : Arc a G u D) (hz : z ∈ domain D)
    {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi/a)) :
    HasDerivAt (fun w : ℂ => Complex.log (1+w*(D y:ℂ))) ((D y:ℂ)/(1+z*(D y:ℂ))) z := by
  have hd := ((hasDerivAt_id' z).mul_const (D y:ℂ)).const_add 1
  rw [one_mul] at hd
  exact hd.clog (in_slit ha hc hz hy)

end
end MayerRatios.Threshold.LogCurve
