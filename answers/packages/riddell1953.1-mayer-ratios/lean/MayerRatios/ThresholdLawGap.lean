module

public import MayerRatios.ThresholdDefs
public import MayerRatios.BarrierLapSeries

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

/-- The interaction is repulsive and vanishes at distances at least twice the core radius. -/
lemma nearest_threshold (ht : Thresholds a τ) : Barrier.Nearest (thresholdGas τ) := by
  let := ht.law
  have hc (x : Space 1) (hx : |x 0| < a) : thresholdGas τ x = 1 := by
    have he : τ (Set.Iic |x 0|) = 0 := by
      rw [← compl_mem_ae_iff]
      filter_upwards [ht.bounds] with t ht'
      exact not_le.mpr (hx.trans_le ht'.1)
    simp [thresholdGas,Measure.real,he]
  have hr (x : Space 1) (hx : 2*a ≤ |x 0|) : thresholdGas τ x = 0 := by
    have he : τ (Set.Iic |x 0|) = 1 := by
      apply (mem_ae_iff_prob_eq_one measurableSet_Iic).mp
      filter_upwards [ht.bounds] with t ht'
      exact ht'.2.trans hx
    simp [thresholdGas,Measure.real,he]
  have hd : Monotone (fun r : ℝ => τ.real (Set.Iic r)) :=
    fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  have hm : Measurable (thresholdGas τ) :=
    measurable_const.sub (hd.measurable.comp (continuous_abs.measurable.comp
      (measurable_pi_apply _)))
  have hn (x : Space 1) : 0 ≤ thresholdGas τ x := by
    apply sub_nonneg.mpr
    simp
  have hu (x : Space 1) : thresholdGas τ x ≤ 1 :=
    sub_le_self _ measureReal_nonneg
  have hl (x : Space 1) : ShiftRoot.rods a x ≤ thresholdGas τ x := by
    unfold ShiftRoot.rods
    split
    · exact (hc x (by assumption)).symm.le
    exact hn x
  have hb (x : Space 1) : thresholdGas τ x ≤ ShiftRoot.rods (2*a) x := by
    unfold ShiftRoot.rods
    split
    · exact hu x
    exact (hr x (le_of_not_gt (by assumption))).le
  have h₁ := (ShiftRoot.rods_law ht.pos).1
  have h₂ := (ShiftRoot.rods_law (mul_pos zero_lt_two ht.pos)).1
  have hi := h₂.integrable.mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa only [Real.norm_of_nonneg (hn x)] using hb x)
  exact Barrier.nearest_of_core ⟨hm,hi,hn,hu,fun x => by simp [thresholdGas],
    h₁.pos.trans_le (integral_mono h₁.integrable hi hl)⟩ ht.pos hc hr

/-- Restricting a nonnegative gap to a fixed threshold gives a shifted tail integral. -/
lemma fixed_gap {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (∫ y in Set.Ici (0:ℝ), if t ≤ y then Real.exp (-s*y) else 0) = Real.exp (t*(-s)) / s := by
  change (∫ y in Set.Ici (0:ℝ), (Set.Ici t).indicator (fun v => Real.exp (-s*v)) y) = _
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Set.inter_eq_left.mpr (Set.Ici_subset_Ici.mpr ht),integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hs),neg_div_neg_eq,mul_comm]

/-- The gap transform is the average of the shifted tail integrals. -/
lemma average_gap (ht : Thresholds a τ) {s : ℝ} (hs : 0 < s) :
    (∫ y in Set.Ici (0:ℝ), Real.exp (-s*y) * (1 - thresholdGas τ (fun _ => y))) =
      (∫ t, Real.exp (t*(-s)) ∂τ) / s := by
  let := ht.law
  let w := fun y t : ℝ => if t ≤ y then Real.exp (-s*y) else 0
  have he (y : ℝ) (hy : 0 ≤ y) : (∫ t, w y t ∂τ) =
      Real.exp (-s*y) * (1 - thresholdGas τ (fun _ => y)) := by
    change (∫ t, (Set.Iic y).indicator (fun _ => Real.exp (-s*y)) t ∂τ) = _
    rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,thresholdGas,
      abs_of_nonneg hy,sub_sub_cancel,mul_comm]
  have hi : IntegrableOn (fun y : ℝ => Real.exp (-s*y)) (Set.Ici 0) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0)
  have hw : Integrable (Function.uncurry w) ((volume.restrict (Set.Ici 0)).prod τ) :=
    (Integrable.comp_fst hi τ).indicator (measurableSet_le measurable_snd measurable_fst)
  rw [← setIntegral_congr_fun measurableSet_Ici he,integral_integral_swap hw,← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [ht.bounds] with t ht'
  exact fixed_gap hs (ht.pos.le.trans ht'.1)

end
end MayerRatios.Threshold
