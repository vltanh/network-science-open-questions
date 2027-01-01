module

public import ReceiverTest.IsolateComparison

@[expose] public section

namespace ReceiverTest

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

/-- The exclusion of repeated arcs adds one to the gain in the sparse regime
with growing count and negligible endpoint collisions. See `lem:isolate`. -/
theorem isolateCorrection (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ) (A : Digraph n),
      1 ≤ η * arcCount A → arcCount A ≤ η * n → mutualCount A = 0 →
      incidenceExcess A ≤ η * arcCount A →
      ∀ d : ℝ, 0 < d → |receiverGain A - poissonGain d (columnTotals A) - 1| ≤ ε := by
  let η := min (1/1000) (ε/512)
  have he : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨η,he,?_⟩
  intro n A hN hn hm hi d hd
  have h : Isolate.Thin A η := ⟨he,min_le_left _ _,hN,hn,hm,hi⟩
  exact (h.estimate hd).trans (by linarith [show η ≤ ε/512 from min_le_right _ _])

end

end ReceiverTest
