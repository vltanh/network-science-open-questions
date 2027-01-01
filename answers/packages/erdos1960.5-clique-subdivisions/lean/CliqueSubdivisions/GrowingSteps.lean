module

public import CliqueSubdivisions.GrowingBracket
public import CliqueSubdivisions.GrowingPivot

@[expose] public section

namespace CliqueSubdivisions

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open GrowingPivot GrowingPivot.Bracket

/-- Simultaneous equality of the first demand and first subdivision steps
for targets of growing order. See `thm:growingsteps`. -/
theorem first_growing_steps (D : ℕ) (hD : 4 ≤ D) (α : ℝ) (hα : 0 < α)
    (hmax : α ≤ min (1/(2*((D:ℝ)+1))) (((D:ℝ)-3)/(512*D))) :
    Tendsto (fun n => prob uniformOrder (fun π : Ordering n =>
      ∀ R : ℕ, R ≤ ⌊(n:ℝ)^α⌋₊ → ∀ H : SimpleGraph (Fin R),
        (∀ i, 2 ≤ deg H i) → (∀ i, deg H i ≤ D) → 0 < demand H D →
          ∃ m, arrives (hubs D (demand H D)) π m ∧ arrives (occurs H) π m))
      atTop (𝓝 1) := by
  change Tendsto (fun n => prob uniformOrder (successAll (n := n) D (targets α n)))
    atTop (𝓝 1)
  have h : Bounds D α := ⟨hD,hα,hmax⟩
  have hl := (covered_limit h).sub (error_limit h)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_one uniform_nonneg (uniform_sum _) _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ha : 0 < start D α n := location_pos hn _ _
  have hc : 0 < finish D α n := location_pos hn _ _
  exact sub_le_iff_le_add.mpr
    (window_bound hD (effort_ok D (targets α n)) hn (half_pos ha)
      (show 0 < 2 * finish D α n by positivity) (Pivot.budget_pos ha hc).le)

end

end CliqueSubdivisions
