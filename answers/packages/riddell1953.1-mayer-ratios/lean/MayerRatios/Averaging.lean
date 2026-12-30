module

public import MayerRatios.Intensity

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f : Space d → ℝ}

def avg (f : Space d → ℝ) (g : (Option ι → Draw d) → ℝ) (z : ι → Draw d) :=
  ∫ w, g (extend z w) ∂draw f

private lemma ext_preserves (hf : Repulsive f) :
    MeasurePreserving (fun w : (ι → Draw d) × Draw d => extend w.1 w.2)
      ((sample ι f).prod (draw f)) (sample (Option ι) f) := by
  have := draw_prob hf
  refine ⟨extend_meas measurable_fst measurable_snd, ?_⟩
  have e : (fun w : (ι → Draw d) × Draw d => extend w.1 w.2) =
      ⇑(MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => Draw d)).symm := by
    funext w i
    cases i <;> rfl
  rw [e]
  exact Measure.pi_map_piOptionEquivProd (fun _ => draw f)

lemma avg_int (hf : Repulsive f) {g : (Option ι → Draw d) → ℝ}
    (hg : Integrable g (sample (Option ι) f)) : Integrable (avg f g) (sample ι f) := by
  have := draw_prob hf
  exact ((ext_preserves hf).integrable_comp_of_integrable hg).integral_prod_left

lemma avg_eq (hf : Repulsive f) {g : (Option ι → Draw d) → ℝ}
    (hg : Integrable g (sample (Option ι) f)) :
    (∫ z, avg f g z ∂sample ι f) = ∫ z, g z ∂sample (Option ι) f := by
  have := draw_prob hf
  have := sample_prob ι hf
  have he := ext_preserves (ι := ι) hf
  have hm := hg.aestronglyMeasurable
  rw [← he.map_eq] at hm ⊢
  rw [integral_map he.measurable.aemeasurable hm]
  exact (integral_prod _ (he.integrable_comp_of_integrable hg)).symm

omit [Fintype ι] in
lemma no_tie (w : Draw d) : ∀ᵐ y ∂draw f, w.2 ≠ y.2 := by
  apply Measure.quasiMeasurePreserving_snd.ae (p := fun s => w.2 ≠ s)
  rw [ae_iff]
  simp [Set.ofPred_eq_eq_singleton']

lemma fixed_int (t : Tree (Option ι)) (hf : Repulsive f) (z : ι → Draw d) :
    Integrable (fun w => t.weight f (extend z w)) (draw f) := by
  have := draw_prob hf
  exact unit_int ((t.weight_meas hf).comp (extend_meas measurable_const measurable_id)) fun _ =>
    t.weight_range hf _

lemma avg_fixed_int (t : Tree (Option (Option ι))) (hf : Repulsive f) (z : ι → Draw d) :
    Integrable (fun w => avg f (t.weight f) (extend z w)) (draw f) := by
  have := draw_prob hf
  let g := fun wy : Draw d × Draw d => t.weight f (extend (extend z wy.1) wy.2)
  have hi : Integrable g ((draw f).prod (draw f)) := unit_int
    ((t.weight_meas hf).comp (extend_meas (extend_meas measurable_const measurable_fst)
      measurable_snd)) fun _ => t.weight_range hf _
  exact hi.integral_prod_left

lemma clash_int (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (p q : Option ι) (w : Draw d) :
    Integrable (fun y => t.insertFactor f z q y * t.clash f z p q w y) (draw f) := by
  have := draw_prob hf
  suffices hm : Measurable (fun y => t.clash f z p q w y) from
    unit_int ((t.factor_meas hf q measurable_const measurable_id).mul hm)
      fun y => unit_mul (t.factor_range hf z q y) (t.clash_range hf z p q w y)
  by_cases h : t.level p ≤ t.level q + 1 ∧ t.level q ≤ t.level p + 1
  · simp only [clash,ite_eq_left h]
    exact hf.meas.comp (measurable_const.sub (measurable_const.add measurable_fst))
  simp [clash,h]

end
end MayerRatios.Tree
