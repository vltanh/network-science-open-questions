module

public import MayerRatios.SmoothLimit
public import MayerRatios.SmoothSpace
public import MayerRatios.SectorGeneric
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section
/-- The smooth topology on compactly supported probability densities is Baire. -/
theorem densityBaire : BaireSpace Family := by
  have : TopologicalSpace.IsCompletelyMetrizableSpace Family := closed.isCompletelyMetrizableSpace
  infer_instance

/-- The zero property is residual in the smooth topology. -/
theorem typicalSmooth :
    ∀ᶠ u : Family in residual _, Positive u.val ∧ Thresholds 1 (measure u.val) ∧
      AllSectors (measure u.val) := by
  obtain ⟨μ,hm,he⟩ := continuousLaw
  have ht : ∀ᶠ x in residual Family, Thresholds 1 (law (μ x)) := by
    filter_upwards [typicalPositive] with x hx
    rw [he]
    exact (smoothGas x.property hx x.property.smooth).1
  have hd (U : Set Family) (ho : IsOpen U) (hu : U.Nonempty) :
      ∃ h : ℝ, 0 < h ∧ ∃ f : ℝ → Family, (∀ᶠ X : ℝ in atTop, f X ∈ U) ∧
        Balanced h (fun X => law (μ (f X))) := by
    obtain ⟨h,hh,hw,u,hu',hl⟩ := farDensity ho hu
    have hv := nearDensity u.property u.property hh hw
    let f := fun X : ℝ => if H : Density (addPair u.val u.val h X)
      then (⟨_,H⟩ : Family) else u
    have hf : ∀ᶠ X in atTop, (f X).val = addPair u.val u.val h X := by
      filter_upwards [hv.2] with X hh'
      simp [f,hh']
    have hfu : Tendsto f atTop (𝓝 u) :=
      tendsto_subtype_rng.mpr (hv.1.congr' (hf.mono fun _ h => h.symm))
    refine ⟨h,hh,f,hfu.eventually (ho.mem_nhds hu'),?_⟩
    intro C hC δ hδ
    filter_upwards [hf, balancedDensity u.property u.property hh hw hl C hC δ hδ] with X hx hg
    rw [he,hx]
    exact hg
  filter_upwards [typicalPositive,typical μ hm ht hd] with x hx hz
  rw [he] at hz
  exact ⟨hx,hz⟩

end
end MayerRatios.Sector.Smooth
