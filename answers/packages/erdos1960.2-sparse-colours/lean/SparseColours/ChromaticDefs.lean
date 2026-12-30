module

public import SparseColours.CriticalDefs

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours

/-- A proper colouring on a labelled graph with the edges in the given word. -/
def admits {n m : ℕ} (ω : Fresh (Fin n) m) (q : ℕ) : Prop :=
  ∃ f : Fin n → Fin q, ∀ i : Fin m, f (ω.val i).val.1 ≠ f (ω.val i).val.2

/-- The fixed-edge probability of chromatic number exactly q, for q ≥ 1. -/
def chromaticProb (n m q : ℕ) : ℝ := avg fun ω : Fresh (Fin n) m =>
  if admits ω q ∧ ¬ admits ω (q-1) then 1 else 0

/-- Lower endpoint of the density interval for chromatic number q, for q ≥ 3. -/
def lowerBoundary (q : ℕ) : ℝ :=
  if h : 3 < q then
    have : NeZero (q-1) := ⟨(Nat.sub_pos_of_lt (lt_trans (Nat.lt_succ_of_le (Nat.le_succ 1)) h)).ne'⟩
    threshold (q-1) 0
  else 1/2

end SparseColours
