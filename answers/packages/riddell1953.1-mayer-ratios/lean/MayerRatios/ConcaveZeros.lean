module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Log concavity of the threshold law excludes limiting zeros off the negative cut. -/
theorem concaveZeros {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hl : ∀ u v h : ℝ, u+h ≤ v → 0 < h →
      τ.real (Set.Ico u (u+h)) * τ.real (Set.Ico (v+h) (v+2*h)) ≤
      τ.real (Set.Ico (u+h) (u+2*h)) * τ.real (Set.Ico v (v+h))) :
    ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by sorry

end
end MayerRatios
