module

public import MayerRatios.Screen
public import MayerRatios.Neighborhood

@[expose] public section

namespace MayerRatios.Away

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped Pointwise
variable {d : ℕ} {f : Space d → ℝ}

private lemma level_set (hf : Repulsive f) :
    ∃ t : ℝ, 0 < t ∧ 0 < volume {x | t < f x} := by
  by_contra! h
  have hz (n : ℕ) : ∀ᵐ x ∂volume, f x ≤ 1/((n:ℝ)+1) := by
    rw [ae_iff]
    simp only [not_le]
    exact nonpos_iff_eq_zero.mp (h _ (by positivity))
  have he : f =ᵐ[volume] fun _ => 0 := by
    filter_upwards [ae_all_iff.mpr hz] with x hx
    exact le_antisymm (le_of_not_gt fun hpos =>
      let ⟨n,hn⟩ := exists_nat_one_div_lt hpos
      (not_lt.mpr (hx n)) hn) (hf.nonneg x)
  have hp := hf.pos
  rw [integral_congr_ae he,integral_zero] at hp
  exact lt_irrefl _ hp

private lemma body (hf : Repulsive f) :
    ∃ t : ℝ, 0 < t ∧ ∃ K : Set (Space d), IsCompact K ∧ 0 < volume K ∧ ∀ x ∈ K, t ≤ f x := by
  obtain ⟨t,ht,hv⟩ := level_set hf
  obtain ⟨K,hK,hc,hp⟩ := (measurableSet_lt measurable_const hf.meas).exists_lt_isCompact hv
  exact ⟨t,ht,K,hc,hp,fun _ h => le_of_lt (hK h)⟩

lemma overlap_near (hf : Repulsive f) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ b : Space d, ‖b‖ < ε → c ≤ overlap f b := by
  obtain ⟨t,ht,K,hc,hp,hK⟩ := body hf
  have hm : 0 < mass f := hf.pos
  have hfK : volume K ≠ ⊤ := hc.measure_lt_top.ne
  have hh := ENNReal.half_pos hp.ne'
  have hq : 0 < (volume K / 2).toReal :=
    ENNReal.toReal_pos hh.ne' ((ENNReal.half_lt_self hp.ne' hfK).trans_le le_top).ne
  have hv := eventually_nhds_zero_measure_vadd_sdiff_lt (μ := volume) hc hc.isClosed hh.ne'
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨(volume K / 2).toReal * (t*t) / mass f,ε,by positivity,hε,?_⟩
  intro b hb
  let s := ((-b) +ᵥ K) ∩ K
  have hv' : volume (((-b) +ᵥ K) \ K) < volume K / 2 := he (by simpa [Metric.mem_ball])
  have hx : volume K / 2 ≤ volume s := by
    by_contra! h
    have hl := measure_le_inter_add_sdiff volume ((-b) +ᵥ K) K
    rw [measure_vadd] at hl
    exact (not_lt.mpr hl) ((ENNReal.add_lt_add h hv').trans_eq (ENNReal.add_halves _))
  have hs : IsCompact s := (hc.vadd (-b)).inter hc
  have hi : Integrable (fun x => f x * f (x+b)) volume := by
    refine hf.integrable.mono_nonneg (hf.meas.mul
      (hf.meas.comp (measurable_id.add_const b))).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)) ?_
    exact Eventually.of_forall fun x => mul_le_of_le_one_right (hf.nonneg x) (hf.le_one _)
  refine div_le_div_of_nonneg_right ?_ hm.le
  calc
    _ ≤ volume.real s * (t*t) :=
      mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hs.measure_lt_top.ne hx) (by positivity)
    _ = ∫ _ : Space d in s, t*t := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ x in s, f x * f (x+b) := by
      refine setIntegral_mono_on (integrableOn_const hs.measure_lt_top.ne) hi.integrableOn
        hs.measurableSet ?_
      rintro x ⟨⟨y,hy,heq⟩,hx'⟩
      have hy' : x+b = y := by rw [←heq]; change -b + y + b = y; abel
      rw [hy']
      exact mul_le_mul (hK _ hx') (hK _ hy) ht.le (hf.nonneg _)
    _ ≤ _ := setIntegral_le_integral hi
      (Eventually.of_forall fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _))

end
end MayerRatios.Away
