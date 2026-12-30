module

public import MayerRatios.ThresholdLogDerivative

@[expose] public section

namespace MayerRatios.Threshold.LogCurve

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ} {z : ℂ}

private lemma positive_integral {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Set.Icc 0 L)) (hn : ∀ y ∈ Set.Icc 0 L, 0 ≤ g y)
    (hp : ∃ y ∈ Set.Icc 0 L, 0 < g y) : 0 < ∫ y in Set.Icc 0 L, g y := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le]
  exact intervalIntegral.integral_pos hL hc (fun y hy => hn y ⟨hy.1.le,hy.2⟩) hp

private lemma im_factor (z : ℂ) (t : ℝ) : (1+z*(t:ℂ)).im = z.im*t := by
  simp [Complex.mul_im]

private lemma log_im_pos (hz : 0 < z.im) {t : ℝ} (ht : 0 < t) :
    0 < (Complex.log (1+z*(t:ℂ))).im := by
  have h : 0 < (1+z*(t:ℂ)).im := by rw [im_factor]; exact mul_pos hz ht
  rw [Complex.log_im]
  exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le)
    (fun he => h.ne ((Complex.arg_eq_zero_iff.mp he.symm).2.symm))

/-- Imaginary parts lie strictly between the two horizontal strip boundaries. -/
lemma upper_value (ha : 0 < a) (hc : Arc a G u D) (hz : 0 < z.im) :
    0 < (value a D z).im ∧ (value a D z).im < Real.pi/a := by
  let L := Real.pi/a
  have hL : 0 < L := div_pos Real.pi_pos ha
  let g := fun y => (Complex.log (1+z*(D y:ℂ))).im
  have hmem : z ∈ domain D := Or.inl hz.ne'
  have hl := log_continuous ha hc hmem
  have hg : ContinuousOn g (Set.Icc 0 L) := Complex.continuous_im.comp_continuousOn hl
  have hi : IntegrableOn (fun y => Complex.log (1+z*(D y:ℂ))) (Set.Icc 0 L) :=
    hl.integrableOn_compact isCompact_Icc
  have he : (value a D z).im = (∫ y in Set.Icc 0 L, g y) / Real.pi := by
    rw [value,Complex.div_ofReal_im]
    exact congrArg (· / Real.pi) (integral_im hi).symm
  rw [he]
  constructor
  · refine div_pos (positive_integral hL hg ?_ ?_) Real.pi_pos
    · intro y hy
      rw [show g y = _ from Complex.log_im (1+z*(D y:ℂ)),Complex.arg_nonneg_iff,im_factor]
      exact mul_nonneg hz.le (heights ha hc hy).1
    exact ⟨0,Set.left_mem_Icc.mpr hL.le,log_im_pos hz (height_pos ha hc)⟩
  have hp : 0 < ∫ y in Set.Icc 0 L, Real.pi - g y := by
    refine positive_integral hL (continuousOn_const.sub hg) ?_ ?_
    · exact fun _ _ => sub_nonneg.mpr (Complex.log_im_le_pi _)
    refine ⟨L,Set.right_mem_Icc.mpr hL.le,?_⟩
    have hend : D L = 0 := hc.last
    simpa [g,hend] using Real.pi_pos
  rw [integral_sub (integrableOn_const isCompact_Icc.measure_ne_top)
    (hg.integrableOn_compact isCompact_Icc),setIntegral_const,smul_eq_mul,
    Real.volume_real_Icc_of_le hL.le,sub_zero,sub_pos] at hp
  exact (div_lt_iff₀ Real.pi_pos).mpr hp

end
end MayerRatios.Threshold.LogCurve
