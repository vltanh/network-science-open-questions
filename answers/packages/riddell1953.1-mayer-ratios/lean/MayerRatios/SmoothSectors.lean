module

public import MayerRatios.SmoothGeneric

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Sector.Smooth
open scoped ContDiff

/-- A fixed smooth monotone Mayer function with zeros in every positive sector. -/
theorem smoothSectors :
    ∃ f : Space 1 → ℝ, Repulsive f ∧ ContDiff ℝ ∞ f ∧
      (∀ x, |x 0| ≤ 1 → f x = 1) ∧ (∀ x, 2 ≤ |x 0| → f x = 0) ∧
      StrictAntiOn (fun r : ℝ => f (fun _ => r)) (Set.Icc 1 2) ∧
      ∀ ε M : ℝ, 0 < ε → 0 < M →
        ∃ K : Set ℂ, IsCompact K ∧ (∀ z ∈ K, M < z.re ∧ 0 < z.im ∧ z.im < ε * z.re) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
            zerosAtLeast (gasSum f (Set.Icc 0 (fun _ => L))) K (c*L) := by
  have : BaireSpace Family := densityBaire
  have : Nonempty Family := ⟨positiveBump.choose⟩
  obtain ⟨u,hp,ht,ha⟩ := (dense_of_mem_residual typicalSmooth).nonempty
  obtain ⟨_,hf,hs⟩ := smoothGas u.property hp u.property.smooth
  exact ⟨_,(Threshold.nearest_threshold ht).toRepulsive,hf,fun _ => smoothCore u.property,
    fun _ => smoothOutside u.property,hs,ha⟩

end
end MayerRatios
