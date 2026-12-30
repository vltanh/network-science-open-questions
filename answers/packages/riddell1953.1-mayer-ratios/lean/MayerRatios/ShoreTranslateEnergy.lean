module

public import MayerRatios.ShoreDefs
public import MayerRatios.ScreenNear

@[expose] public section

namespace MayerRatios.Shore.Translation

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)}

def lost (A : Set (Space d)) (u : Space d) := {x | x ∈ A ∧ x+u ∉ A}

/-- Volume fraction lost upon imposing one additional displacement. -/
def fraction (A : Set (Space d)) (u : Space d) :=
  volume.real (lost A u) / volume.real A

lemma finite (hv : 0 < volume.real A) : volume A ≠ ⊤ :=
  (ENNReal.toReal_pos_iff.mp hv).2.ne

lemma lost_sub (A : Set (Space d)) (u : Space d) : lost A u ⊆ A :=
  fun _ h => h.1

lemma nonneg (A : Set (Space d)) (u : Space d) : 0 ≤ fraction A u :=
  div_nonneg measureReal_nonneg measureReal_nonneg

lemma at_most_one (hv : 0 < volume.real A) (u : Space d) : fraction A u ≤ 1 :=
  (div_le_one hv).mpr (measureReal_mono (lost_sub _ _) (finite hv))

lemma triangle (hv : 0 < volume.real A) (u v : Space d) :
    fraction A (u+v) ≤ fraction A u + fraction A v := by
  let S := (fun x => x+u) ⁻¹' lost A v
  have hs : lost A (u+v) ⊆ lost A u ∪ S := by
    rintro x ⟨hx,hx'⟩
    by_cases hu : x+u ∈ A
    · exact .inr ⟨hu,by rwa [add_assoc]⟩
    exact .inl ⟨hx,hu⟩
  have he : volume S = volume (lost A v) := measure_preimage_add_right _ _ _
  have hm : volume (lost A u ∪ S) ≠ ⊤ :=
    measure_union_ne_top (measure_ne_top_of_subset (lost_sub _ _) (finite hv)) (by
      rw [he]; exact measure_ne_top_of_subset (lost_sub _ _) (finite hv))
  have h := (measureReal_mono hs hm).trans (measureReal_union_le _ _)
  rw [show volume.real S = volume.real (lost A v) by rw [Measure.real,he,Measure.real]] at h
  rw [fraction,fraction,fraction,← add_div]
  exact div_le_div_of_nonneg_right h hv.le

private lemma lost_volume (ha : MeasurableSet A) (u : Space d) :
    (∫ x in A, Aᶜ.indicator (fun _ => (1:ℝ)) (x+u)) = volume.real (lost A u) := by
  let S := (fun x => x+u) ⁻¹' Aᶜ
  have hs : MeasurableSet S := ha.compl.preimage (measurable_id.add_const u)
  have he : (fun x => Aᶜ.indicator (fun _ => (1:ℝ)) (x+u)) = S.indicator (fun _ => 1) := by
    funext x
    simp [S,Set.indicator]
  rw [he,setIntegral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  rfl

lemma measurable_fraction (ha : MeasurableSet A) : Measurable (fraction A) := by
  have hm : Measurable (fun q : Space d × Space d => Aᶜ.indicator (fun _ => (1:ℝ)) (q.2+q.1)) :=
    (measurable_const.indicator ha.compl).comp (measurable_snd.add measurable_fst)
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict A)).measurable
  simp_rw [lost_volume ha] at hi
  exact hi.div_const _

private lemma hit_integral (hf : Repulsive f) (ha : MeasurableSet A) (x : Space d) :
    (∫ u, f u * Aᶜ.indicator (fun _ => (1:ℝ)) (x+u)) = ∫ y in Aᶜ, f (x-y) := by
  rw [← integral_indicator ha.compl,
    ← integral_add_left_eq_self (Aᶜ.indicator (fun y => f (x-y))) x]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  by_cases hu : x+u ∈ Aᶜ <;> simp [hu,hf.even]

private lemma hit_int (hf : Repulsive f) (ha : MeasurableSet A) (hv : 0 < volume.real A) :
    Integrable (Function.uncurry
      (fun u x => f u * Aᶜ.indicator (fun _ => (1:ℝ)) (x+u)))
      (volume.prod (volume.restrict A)) := by
  have hc : IntegrableOn (fun _ => (1:ℝ)) A := integrableOn_const (finite hv)
  have hm : Measurable (fun q : Space d × Space d =>
      f q.1 * Aᶜ.indicator (fun _ => (1:ℝ)) (q.2+q.1)) :=
    (hf.meas.comp measurable_fst).mul
      ((measurable_const.indicator ha.compl).comp (measurable_snd.add measurable_fst))
  refine (hf.integrable.mul_prod hc).mono hm.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  by_cases hq : q.2+q.1 ∈ Aᶜ <;> simp [Function.uncurry,hq]

lemma energy (hf : Repulsive f) (ha : MeasurableSet A) (hv : 0 < volume.real A) :
    (∫ u, f u * fraction A u) = crossing f A Aᶜ / volume.real A := by
  unfold crossing
  simp_rw [← hit_integral hf ha]
  rw [← integral_integral_swap (hit_int hf ha hv),← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [integral_const_mul,lost_volume ha,fraction,mul_div_assoc]

lemma weighted_bound (hf : Repulsive f) (hv : 0 < volume.real A) (u : Space d) :
    ‖f u * fraction A u‖ ≤ f u := by
  rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (nonneg _ _))]
  exact mul_le_of_le_one_right (hf.nonneg _) (at_most_one hv _)

lemma weighted_int (hf : Repulsive f) (ha : MeasurableSet A) (hv : 0 < volume.real A) :
    Integrable (fun u => f u * fraction A u) :=
  hf.integrable.mono' (hf.meas.mul (measurable_fraction ha)).aestronglyMeasurable
    (Eventually.of_forall (weighted_bound hf hv))

end
end MayerRatios.Shore.Translation
