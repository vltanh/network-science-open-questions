module

public import CliqueSubdivisions.GrowingRegularLimit
public import CliqueSubdivisions.GrowingScale

@[expose] public section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Finset Filter Topology Bare
open scoped BigOperators Classical

/-- Simultaneous core regularity and degree supplies throughout the growing bracket. -/
theorem regular_window {D : ℕ} {α δ : ℝ} (h : Bounds D α) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hα : α*32*(D:ℝ) ≤ (D-3)*δ) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ m ∈ steps n D (start D α n) (finish D α n),
        let z := stepZ n (m.val+1)
        let S := reveal π (m.val+1)
        Regular z (δ/100) S ∧ ¬ hubs (D+1) 1 S ∧
          supply (host S) D ≤ roots n z δ ∧ targets α n ≤ roots n z δ ∧
          targets α n ≤ supply (host S) (D-1))) atTop (𝓝 1) := by
  exact Window.regular_of_scale h hδ hδ' hα
    (scale_control h (show 0 < δ/200 by positivity))

end CliqueSubdivisions.GrowingPivot.Bracket
