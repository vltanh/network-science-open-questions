module

public import MayerRatios.SwitchCompactRegion

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Metric Compactness

variable {y b p : ℝ} {s t : ℂ}

/-- A fixed positive gain in real part confines a pair to a compact set. -/
theorem compactPairs (hp : 0 < p) (hp' : p ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    IsCompact {u : ℂ × ℂ | u.1 ∈ region p ∧ pair p u.1 u.2 ∧ u.1.re+δ ≤ u.2.re} := by
  obtain ⟨M, hM⟩ := first_bound hp hp' hd
  have hc := bounded_region hp hp' M
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    ((g_continuous hp hp').mono (fun _ h => h.1))
  apply (hc.prod (isCompact_closedBall (0:ℂ) (C * Real.exp (2*|(-1:ℝ)|)))).of_isClosed_subset
    (pairs_closed p δ)
  rintro ⟨s, t⟩ ⟨hs, he, ht⟩
  have h : s ∈ {w : ℂ | w ∈ region p ∧ w.re ≤ M} := ⟨hs, hM s t hs he ht⟩
  refine ⟨h, ?_⟩
  rw [mem_closedBall_zero_iff]
  exact (second_bound hp hp' hd hs he ht).trans
    (mul_le_mul_of_nonneg_right (hC s h) (Real.exp_pos _).le)

end
end MayerRatios.Switch
