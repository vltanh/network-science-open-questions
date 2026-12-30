module

public import MayerRatios.IslandDefs

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Affine

def embed (t : ℝ) : Axis := fun _ => t

def window (p : ℝ × ℝ) : Set Axis := {x | x 0 ∈ Set.Ico p.1 p.2}

def chart (a b t : ℝ) := embed (a+b*t)

lemma measurable_embed : Measurable embed :=
  Measurable.of_eval fun _ => measurable_id

lemma measurable_window (p : ℝ × ℝ) : MeasurableSet (window p) :=
  (measurable_pi_apply 0) measurableSet_Ico

lemma measurable_chart (a b : ℝ) : Measurable (chart a b) :=
  measurable_embed.comp (by fun_prop : Measurable (fun t => a+b*t))

lemma embed_volume : volume.map embed = volume := by
  have h := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).map_eq
  rw [MeasurableEquiv.funUnique_symm_apply] at h
  exact h

lemma chart_volume (a : ℝ) {b : ℝ} (hb : 0 < b) :
    volume.map (chart a b) = ENNReal.ofReal b⁻¹ • volume := by
  have hs : Measurable (fun t : ℝ => b*t) := by fun_prop
  have ha : Measurable (fun t : ℝ => a+t) := by fun_prop
  change volume.map (embed ∘ ((a+·) ∘ (b*·))) = _
  rw [← Measure.map_map measurable_embed (ha.comp hs), ← Measure.map_map ha hs,
    Real.map_volume_mul_left hb.ne', Measure.map_smul _ ha.aemeasurable,
    map_add_left_eq_self, Measure.map_smul _ measurable_embed.aemeasurable, embed_volume,
    abs_of_pos (inv_pos.mpr hb)]

lemma chart_preimage (a : ℝ) {b : ℝ} (hb : 0 < b) :
    chart a b ⁻¹' window (a, a+b) = Set.Ico (0:ℝ) 1 := by
  ext t
  change (a ≤ a+b*t ∧ a+b*t < a+b) ↔ 0 ≤ t ∧ t < 1
  rw [le_add_iff_nonneg_right, add_lt_add_iff_left, mul_nonneg_iff_of_pos_left hb]
  exact and_congr_right' (by simpa using (mul_lt_mul_iff_right₀ hb (b := t) (c := 1)))

lemma chart_uniform (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (volume.restrict (Set.Ico (0:ℝ) 1)).map (chart a b) =
      ENNReal.ofReal b⁻¹ • volume.restrict (window (a, a+b)) := by
  rw [← chart_preimage a hb, ← Measure.restrict_map (measurable_chart _ _)
    (measurable_window _), chart_volume a hb, Measure.restrict_smul]

end Affine

end
end MayerRatios.Rods.Islands
