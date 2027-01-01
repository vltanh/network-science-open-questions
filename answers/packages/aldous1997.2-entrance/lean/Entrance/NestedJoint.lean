module

public import Entrance.NestedComponents

@[expose] public section

namespace Entrance.Forward

open Finset MeasureTheory ProbabilityTheory Filter Topology
open Entrance.Avoidance Entrance.Fluctuation
open scoped Classical

noncomputable section

open Nested

/-- Joint component mark masses and shifted stopping times agree at any fixed
family of positive levels. See `lem:joint`. -/
theorem jointMark (A : GraphArray) (n m : ℕ) (s : Fin m → ℝ) (hs : ∀ i, 0 < s i)
    (F : (Fin m → ℝ) → ℝ) (_hF : Continuous F) (_hB : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    experiment A n (fun _ M => F (fun i => M (s i))) =
      ∫ a, F (fun i => reading (A.x n) (A.q n) a (s i))
        ∂Fluctuation.clocks (fun i => A.q n * A.x n i) := by
  unfold experiment
  rw [queue_integral (A.pos n) (A.rate n) hs]
  refine Eq.trans ?_ (integral_identity (A.pos n) (A.rate n) (A.edges n) hs F)
  exact sum_congr rfl fun G _ =>
    congrArg (A.ν n G * ·) (graph_integral (A.pos n) hs G F)

end

end Entrance.Forward
