module

public import MayerRatios.IslandImageWindows

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open MayerRatios.Rods.Islands.Affine

/-- Marked points have the prescribed atomic law. Spreading the marks gives uniform
measure on the union for large m. -/
theorem markImage {A : Sites} (ha : ∀ p ∈ A, 0 < p.2) (hd : (A.map Prod.fst).Nodup) :
    IsFiniteMeasure (marks A) ∧ (marks A).map base = atSites A ∧
      ∀ᶠ m in atTop, (marks A).map (spread m) =
        ENNReal.ofReal ((u m ^ 2)⁻¹) • volume.restrict (region (A.map (attach m))) := by
  induction A with
  | nil =>
    have he : region [] = ∅ := by
      ext x
      simp [region]
    simp [marks, atSites, he]
    infer_instance
  | cons p A ih =>
    obtain ⟨hp, ha⟩ := List.forall_mem_cons.mp ha
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨hf, hb, hu⟩ := ih ha hd.2
    have hs := oneSite_finite p
    rw [show marks (p :: A) = oneSite p + marks A from rfl]
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Measure.map_add _ _ measurable_base, oneSite_base, hb]
      rfl
    filter_upwards [hu, disjoint_region hd.1] with m hm hdis
    rw [Measure.map_add _ _ (measurable_spread m), oneSite_spread hp, hm,
      List.map_cons, region_cons, Measure.restrict_union' hdis (measurable_window _),
      smul_add]

end
end MayerRatios.Rods.Islands
