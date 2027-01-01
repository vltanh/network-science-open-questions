module

public import ReceiverTest.RarePoisson

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

open Rare

/-- The law of the fitted difference at bounded total intensity. See `ext:collision`. -/
theorem matchingLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : graphNull x b P) (a : ℝ) (ha : 0 ≤ a)
    (hh : Tendsto (fun n : ℕ => n * degree x n) atTop (𝓝 a)) :
    Tendsto (fun n => (⟨(P n).map (fun ω => pluginDiff ω.1), inferInstance⟩ :
      ProbabilityMeasure ℝ)) atTop
      (@nhds (ProbabilityMeasure ℝ) _ (⟨(poissonMeasure a.toNNReal).map matchingShift, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  obtain ⟨R,hp,hr⟩ := poissonCoupling x b hc
  exact graph_transfer hl hr id (fun _ ω => matchingShift (total ω))
    ⟨(poissonMeasure a.toNNReal).map matchingShift,inferInstance⟩
    (matching_close hc hr tendsto_id hh) (matching_char hc hr tendsto_id ha hh)

end

end ReceiverTest
