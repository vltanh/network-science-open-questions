module

public import LateClique.RegularDisconnection

@[expose] public section
open Filter Topology
noncomputable section

namespace LateClique

/-- The limiting cubic disconnection constant and a rational enclosure. -/
theorem cubicConstant :
    ∃ L : ℝ, Tendsto (fun j : ℕ => (j:ℝ)^4 * tailProb (fullSet 4) (fullSet 4) j)
      atTop (𝓝 L) ∧
      74310319 / 1000000 < regularConstant 3 L ∧ regularConstant 3 L < 74310321 / 1000000 ∧
      Tendsto (fun n => conditional n 3 * (Real.log n)^8) (evenOrders 3)
        (𝓝 (regularConstant 3 L)) := by
  sorry

end LateClique
