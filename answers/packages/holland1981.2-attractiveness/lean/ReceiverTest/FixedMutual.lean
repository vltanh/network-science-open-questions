module

public import ReceiverTest.ProfileValue

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

open Margins

/-- The Poisson approximation has a deterministic error controlled by the largest margin and the mutual count. See `lem:fixed`. -/
theorem fixedMutual {n : ℕ} (A : Digraph n) (hn : 0 < n) (Δ d : ℝ)
    (hΔ : validMargin A Δ) (hd : 0 < d) :
    |receiverGain A - poissonGain d (columnTotals A)| ≤
      48*((1+Δ)^2 + mutualCount A)*(1+Real.log n) := by
  have hu : fullSup A ≤ fullValue (out A) (incoming A) (arcCount A) + Margins.error A Δ := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w,rfl⟩
    exact upper_full A hn hΔ _ _ _
  have hv : senderSup A ≤ senderValue (out A) (arcCount A) + Margins.error A Δ := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨w,rfl⟩
    exact upper_sender A hn hΔ _ _
  rw [gain_eq hn hd,gain_values,show receiverGain A = 2*(fullSup A-senderSup A) by rfl]
  unfold Margins.error at hu hv
  exact abs_le.mpr ⟨by linarith only [full_value A,hv],
    by linarith only [sender_value A hn,hu]⟩

end ReceiverTest
