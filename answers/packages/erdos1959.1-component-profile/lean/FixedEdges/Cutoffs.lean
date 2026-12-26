module

public import FixedEdges.Matching

/-! Size and excess cutoffs for a full component profile. -/

@[expose] public noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace FixedEdges

variable {n : ℕ}

/-- Positive excess of a component. Trees and unicyclic components contribute zero. -/
def excess (G : SimpleGraph (Fin n)) (c : G.ConnectedComponent) : ℕ :=
  (entry G c).2 - (entry G c).1

/-- The retained profiles have no small complex component. Above the budget H,
all positive excess must belong to one component. -/
def retained (K H : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  letI := Fintype.ofFinite G.ConnectedComponent
  (∀ c, 0 < excess G c → K ≤ (entry G c).1) ∧
    ((∑ c, excess G c) ≤ H ∨
      ∃ c, H < excess G c ∧ ∀ j, j ≠ c → excess G j = 0)

/-- Multiply the connected-count ratios over all components of a retained graph. -/
def weight (K H : ℕ) (r : ℕ × ℕ → ℝ) (G : SimpleGraph (Fin n)) : ℝ :=
  letI := Fintype.ofFinite G.ConnectedComponent
  if retained K H G then ∏ c, r (entry G c) else 0

/-- Error per unit of positive excess through H and absolute ratio error
above H. Ratios at infeasible pairs may be set to one. -/
def controlled (K H : ℕ) (r : ℕ × ℕ → ℝ) (α δ : ℝ) : Prop :=
  (∀ p, 0 ≤ r p) ∧
  (∀ p, p.2 ≤ p.1 → r p = 1) ∧
  (∀ p, K ≤ p.1 → p.2 - p.1 ≤ H → |1 - r p| ≤ α * ↑(p.2 - p.1)) ∧
  (∀ p, K ≤ p.1 → H < p.2 - p.1 → |1 - r p| ≤ δ)

end FixedEdges
