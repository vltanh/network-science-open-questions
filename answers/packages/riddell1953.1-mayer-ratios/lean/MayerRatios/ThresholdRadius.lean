module

public import MayerRatios.ThresholdExpansion
public import MayerRatios.GapStrict

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {u D : ℝ → ℝ} {G : ℂ → ℂ} {f : Space 1 → ℝ}

lemma normalized (hf : Repulsive f) (n : ℕ) :
    0 < radius f ^ n * moment f n ∧ radius f ^ n * moment f n ≤ 1 := by
  rw [← Jacobi.radius_moment hf n]
  obtain ⟨ha,hb⟩ := (growthBounds (by decide) hf).2.2.1 n
  have hg : 0 < growth f := Real.exp_pos _
  exact ⟨div_pos (zero_lt_one.trans_le ha) (pow_pos hg _),
    (div_le_one (by positivity)).mpr hb⟩

lemma mass_comparison (hc : Arc a G u D) (n : ℕ) :
    integralMoment a D (n+1) ≤ D 0 * integralMoment a D n := by
  unfold integralMoment
  rw [← mul_div_assoc,← integral_const_mul]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    ((hc.contD.pow _).integrableOn_Icc)
    ((continuousOn_const.mul (hc.contD.pow _)).integrableOn_Icc)
    measurableSet_Icc ?_) Real.pi_pos.le
  intro y hy
  obtain ⟨hn,hu⟩ := hc.range hy
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hu (pow_nonneg hn _)

lemma radius_lower (hf : Repulsive f) (hc : Arc a G u D)
    (hm : ∀ n, moment f n = integralMoment a D n) : (radius f)⁻¹ ≤ D 0 := by
  have hr := (activityLaw (by decide) hf).1
  rw [inv_le_iff_one_le_mul₀ hr]
  refine le_of_tendsto' (Jacobi.ratio (by decide) hf) fun n => ?_
  dsimp only
  rw [Jacobi.radius_moment hf,Jacobi.radius_moment hf,div_le_iff₀ (normalized hf n).1,
    hm,hm,pow_succ]
  exact (mul_le_mul_of_nonneg_left (mass_comparison hc n)
    (mul_nonneg (pow_nonneg hr.le n) hr.le)).trans_eq (by ring)

lemma interval_lower (hc : Arc a G u D) {b : ℝ} (hb : 0 < b) (hb' : b ≤ Real.pi/a)
    (n : ℕ) : b * D b^(n+1) ≤ integralMoment a D n * Real.pi := by
  let I := Set.Icc (0:ℝ) (Real.pi / a)
  have his : Set.Icc 0 b ⊆ I := Set.Icc_subset_Icc le_rfl hb'
  have hi : IntegrableOn (fun y => D y^(n+1)) I := (hc.contD.pow (n+1)).integrableOn_Icc
  have hv : (∫ _ : ℝ in Set.Icc 0 b, D b^(n+1)) = b*D b^(n+1) := by
    rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hb.le,smul_eq_mul]
  rw [integralMoment,div_mul_cancel₀ _ Real.pi_pos.ne',← hv]
  refine le_trans (setIntegral_mono_on
    (integrableOn_const (C := D b^(n+1)) isCompact_Icc.measure_ne_top)
    (hi.mono_set his) measurableSet_Icc ?_)
    (setIntegral_mono_set hi ?_ (Eventually.of_forall fun _ => @his _))
  · intro y hy
    have ht : b ∈ I := ⟨hb.le,hb'⟩
    exact pow_le_pow_left₀ (hc.range ht).1 (hc.anti.antitoneOn (his hy) ht hy.2) _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact pow_nonneg (hc.range hy).1 _

lemma radius_exact (hf : Repulsive f) (ha : 0 < a) (hc : Arc a G u D)
    (hm : ∀ n, moment f n = integralMoment a D n) : D 0 = (radius f)⁻¹ := by
  refine le_antisymm (le_of_not_gt fun h => ?_) (radius_lower hf hc hm)
  have hr := (activityLaw (by decide) hf).1
  have hu := div_pos Real.pi_pos ha
  have ht : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (D 0)) :=
    (hc.contD 0 ⟨le_rfl,hu.le⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hu))
  have hi : ∀ᶠ b in 𝓝[>] (0:ℝ), b ∈ Set.Icc 0 (Real.pi/a) := Icc_mem_nhdsGT hu
  obtain ⟨b,hb,hb',hd⟩ := ((ht.eventually (lt_mem_nhds h)).and
    (hi.and (self_mem_nhdsWithin : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b))).exists
  have hb₀ := (inv_pos.mpr hr).trans hb
  have hz := (inv_lt_iff_one_lt_mul₀ hr).mp hb
  have hL := tendsto_pow_atTop_atTop_of_one_lt hz
  obtain ⟨n,hn⟩ := (hL.eventually (eventually_gt_atTop (Real.pi/(b * D b)))).exists
  rw [div_lt_iff₀ (mul_pos hd hb₀),mul_pow] at hn
  have he := mul_le_mul_of_nonneg_left (interval_lower hc hd hb'.2 n) (pow_nonneg hr.le n)
  rw [← hm,pow_succ] at he
  linarith only [hn,he,mul_le_mul_of_nonneg_right (normalized hf n).2 Real.pi_pos.le]

end
end MayerRatios.Threshold
