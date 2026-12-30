module

public import MayerRatios.RodsZeros

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- An explicit pair of facing triples detects any failure of midpoint log concavity. -/
theorem sixSiteObstruction {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hf : ¬∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) :
    ∃ x h d t : ℝ, 1 ≤ x ∧ 0 < h ∧ h < 1 ∧ 1 ≤ d ∧ d < 1+h ∧
      0 < τ.real (Set.Iic d) ∧ 0 < t ∧
      let w := t^2 * τ.real (Set.Iic d)
      let A : List (ℝ × ℝ) := [(-d,t),(-h,w),(0,t),(x,t),(x+h,w),(x+d,t)]
      let μ : Measure (Space 1) :=
        (A.map fun p => ENNReal.ofReal p.2 • Measure.dirac (fun _ : Fin 1 => p.1)).sum
      ∃ z : ℂ, 0 < z.im ∧
        (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
          ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0 := by
  obtain ⟨x,h,d,t,hx,hh,hw,hd,he,ha,ht',z,hz,h0⟩ := Rods.facingObstruction ht hf
  refine ⟨x,h,d,t,hx,hh,hw,hd,he,ha,ht',z,hz,?_⟩
  simp only [Rods.grand,Rods.coefficient,Rods.before,implies_true,ite_true] at h0
  exact h0

end
end MayerRatios
