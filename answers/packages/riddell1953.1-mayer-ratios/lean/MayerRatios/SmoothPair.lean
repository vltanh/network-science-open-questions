module

public import MayerRatios.SmoothPairContract
public import MayerRatios.SmoothPairDecay

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical ContDiff
noncomputable section

/-- Smooth densities supported away from the lower endpoint are dense. -/
theorem farDensity {U : Set Family} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ h : ℝ, 0 < h ∧ h < 1/2 ∧ ∃ u : Family, u ∈ U ∧ Located u.val (1+2*h) 2 := by
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨u,hu⟩ := hu
  have h := (Pair.contract u.property).eventually (hV.mem_nhds (show u.val ∈ V from hu))
  obtain ⟨d,hd,hd'⟩ := (h.and self_mem_nhdsWithin).exists
  have hd₁ : 1 < d := hd'
  have hd₀ := zero_lt_one.trans hd₁
  have hinv : 1/d < 1 := (div_lt_one hd₀).mpr hd₁
  obtain ⟨hr,hl⟩ := rescaled u.property (c := 2-1/d) (by linarith) hd₀
    (by linarith)
  refine ⟨(1-1/d)/2, by linarith, by linarith [one_div_pos.mpr hd₀], ⟨_,hr⟩, hd, ?_⟩
  rw [sub_add_cancel] at hl
  rw [show 1+2*((1-1/d)/2) = 2-1/d by ring]
  exact hl

end
end MayerRatios.Sector.Smooth
