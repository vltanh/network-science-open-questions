module

public import MayerRatios.SoftDefs

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Equation `eq:softsum`, coefficient form. Integrate particles from left to right
with the product of all interactions with the earlier particles in the state. -/
theorem transform (hf : Law f) (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun L : ℝ => Real.exp (-r*L) * gasCoeff f (sectionBox L) (n+1))
      (Set.Ici 0) ∧
    (∫ L : ℝ in Set.Ici 0, Real.exp (-r*L) * gasCoeff f (sectionBox L) (n+1)) =
      (r^2)⁻¹ * walk f r n (gap f) := by sorry

end
end MayerRatios.Soft
