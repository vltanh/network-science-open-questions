module

public import CliqueSubdivisions.J1Base

@[expose] public section

namespace CliqueSubdivisions.Arrival

open Finset
open scoped BigOperators

noncomputable section

/-- Positive equally spaced observation times ending at T. -/
def mesh (T : ℝ) (k : ℕ) (i : Fin (k+1)) : ℝ :=
  ((i.val:ℝ)+1)*T/((k:ℝ)+1)

/-- Zero initial sample, a flat ending and at most one arrival per mesh cell. -/
def Fine {r : ℕ} (T : ℝ) (k : ℕ) (z : Fin (k+1) → Fin r → ℕ) : Prop :=
  z 0 = 0 ∧ (∃ j, mesh T k j < T ∧ z j = z (Fin.last k)) ∧
    ∀ i : Fin k, (∑ a, z i.succ a) ≤ (∑ a, z i.castSucc a) + 1

end

end CliqueSubdivisions.Arrival
