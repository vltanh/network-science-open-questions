module

public import MayerRatios.RodsTransfer

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Rods

/-- All partition zeros are real and strictly negative for any finite activity measure. -/
theorem realZeros {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hl : ∀ u v h : ℝ, u+h ≤ v → 0 < h →
      τ.real (Set.Ico u (u+h)) * τ.real (Set.Ico (v+h) (v+2*h)) ≤
      τ.real (Set.Ico (u+h) (u+2*h)) * τ.real (Set.Ico v (v+h)))
    (μ : Measure (Space 1)) [IsFiniteMeasure μ] (z : ℂ)
    (hz : (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
      ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0) :
    z.im = 0 ∧ z.re < 0 := by
  apply negative_axis (μ := μ) (z := z) ht hl none
  simpa only [grand,coefficient,before,implies_true,ite_true] using hz

end
end MayerRatios
