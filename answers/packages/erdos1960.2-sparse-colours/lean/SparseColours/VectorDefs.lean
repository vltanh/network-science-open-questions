module

public import SparseColours.ShiftDefs

/-! The common binomial component of the joint law of first failure times. -/

@[expose] public section

open scoped Classical
noncomputable section

namespace SparseColours

/-- The coordinate (i,r) uses p+i colours and permits r monochromatic edges. -/
abbrev HitIndex (p Q R n : ℕ) := Fin (Q+1-p) × Fin (R*n+1)

/-- First infeasible indices in the same uniform ordering of all simple edges.
An always feasible coordinate has value one past the final index. -/
def hitTimes (p Q R n : ℕ) [NeZero p] (ω : Fresh (Fin n) (n.choose 2)) :
    HitIndex p Q R n → ℕ :=
  fun i => ⌊total (feasible (p+i.1.val) i.2.val) 0 ω.val⌋₊

/-- All signed differences, retaining the labels of the crossing times. -/
def hitDiff {I : Type} (x : I → ℕ) (i j : I) : ℤ := (x i : ℤ) - x j

/-- Excess of edges over vertices in the smallest obstruction to p-colourability. -/
def paletteExcess (p : ℕ) : ℕ := (p+1)*(p-2)/2

end SparseColours
