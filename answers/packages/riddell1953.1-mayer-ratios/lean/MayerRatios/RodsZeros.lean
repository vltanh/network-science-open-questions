module

public import MayerRatios.RodsTransfer
public import MayerRatios.RodsFailure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Rods

/-- Universal real-rootedness is equivalent to log concavity of the gap probabilities. -/
theorem realZeros {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (μ : Measure (Space 1)) [IsFiniteMeasure μ] (z : ℂ),
      (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
        ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0 →
      z.im = 0 ∧ z.re < 0 := by
  constructor
  · intro hl μ _ z he
    apply negative_axis (μ := μ) ht hl none
    simpa only [grand,coefficient,before,implies_true,ite_true] using he
  intro h
  by_contra hc
  obtain ⟨x,u,d,t,_,_,_,_,_,_,_,z,hz,he⟩ := facingObstruction ht hc
  have := Atomic.sites_finite (facing x u d (allowed τ d) t)
  simp only [grand,coefficient,before,implies_true,ite_true] at he
  exact hz.ne (h _ z he).1.symm

end
end MayerRatios
