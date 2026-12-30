module

public import MayerRatios.RodsSlopeLeft

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The discretization preserves log concavity of the cumulative probabilities. -/
theorem gridConcave {τ : Measure ℝ} (ht : Thresholds 1 τ) (hc : LogGaps τ)
    {m : ℕ} (hm : 0 < m) : LogGrid (Concave.Mesh.weight τ 0 m) := by
  let F := cumulative (Concave.Mesh.weight τ 0 m)
  have hp : ∀ i, 0 < F i := Cumulative.positive ht hm
  have hs : Antitone (fun i => F (i+1) / F i) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [div_le_div_iff₀ (hp (i+1)) (hp i), mul_comm _ (F i), ← sq]
    exact Cumulative.adjacent ht hc hm i
  intro i j hij
  have h := (div_le_div_iff₀ (hp j) (hp i)).mp (hs hij)
  rwa [mul_comm _ (F i)] at h

end
end MayerRatios.Rods
