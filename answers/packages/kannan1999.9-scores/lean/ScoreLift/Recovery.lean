module

public import ScoreLift.RecoveryBand

@[expose] public section

namespace ScoreLift

open Finset Recovery
open scoped BigOperators Classical

noncomputable section

/-- A fixed exponent gives both the promised band and a uniform vanishing relative error.
See `thm:batch-band`. -/
theorem batchBand (α : ℝ) (hα : 0 < α) :
    ∃ k : ℕ, 3 ≤ k ∧ ((k:ℝ)+1)*α ≥ 3 ∧
      (∀ r c, ∀ s ∈ batch k r c, promised r.length s ((s.length:ℝ)^α)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ r c, ∀ s ∈ batch k r c, M ≤ s.length →
        promised r.length s (ε*(s.length:ℝ)^α)) ∧
      ∀ (oracle : List ℕ → ℕ),
        (∀ s, Nonempty (Fiber s.get) → band s ((s.length:ℝ)^α) → oracle s = queryCount s) →
        ∀ r c, decode k r c ((batch k r c).map oracle) = Nat.card (Tables r.get c.get) := by
  let k := 3 + ⌈3/α⌉₊
  have hk : 3 ≤ k := Nat.le_add_right _ _
  have he : ((k:ℝ)+1)*α ≥ 3 := by
    have h : 3/α ≤ (k:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ 3))
    exact (div_le_iff₀ hα).mp (h.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨k,hk,he,uniform hk hα he,fun _ hε => negligible hk hα he hε,?_⟩
  intro oracle ho r c
  apply batchRecovery k hk r c oracle
  intro s hs
  have h := uniform hk hα he r c s hs
  exact ho _ h.1 h.2.1

end

end ScoreLift
