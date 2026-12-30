module

public import SparseColours.ShiftDefs

/-! The common binomial component of the joint law of the first failure times. -/

@[expose] public section

open scoped Classical
noncomputable section

namespace SparseColours

/-- The coordinate (i,r) uses i+3 colours and permits r monochromatic edges. -/
abbrev HitIndex (Q R n : ℕ) := Fin (Q-2) × Fin (R*n+1)

/-- First infeasible indices in the same uniform ordering of all simple edges.
An always feasible coordinate has value one past the final index. -/
def hitTimes (Q R n : ℕ) (ω : Fresh (Fin n) (n.choose 2)) : HitIndex Q R n → ℕ :=
  fun i => ⌊total (feasible (i.1.val+3) i.2.val) 0 ω.val⌋₊

/-- All signed differences, retaining the labels of the crossing times. -/
def hitDiff {I : Type} (x : I → ℕ) (i j : I) : ℤ := (x i : ℤ) - x j

end SparseColours
