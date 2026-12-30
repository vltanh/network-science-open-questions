module

public import SparseColours.ShiftDefs

/-! The common binomial component of the joint law of the first failure times. -/

@[expose] public section

open Filter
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

/-- A uniform finite vector and an independent string of fair coins approximate
the joint law. Every coordinate has nearly fair parity jointly with all the gaps. -/
def JointShift : Prop :=
  ∀ Q R : ℕ, 3 ≤ Q → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (b M : ℕ) (Z : Fin M → HitIndex Q R n → ℕ), c*n ≤ b ∧ 0 < M ∧
    (∀ φ : (HitIndex Q R n → ℕ) → ℝ, (∀ x, |φ x| ≤ 1) →
      |avg (fun ω => φ (hitTimes Q R n ω)) -
        avg (fun s => fairMean b (fun j => φ (fun i => Z s i + j)))| ≤ C/n) ∧
    ∀ (i : HitIndex Q R n) (ψ : (HitIndex Q R n → HitIndex Q R n → ℤ) → ℝ),
      (∀ d, |ψ d| ≤ 1) →
      |avg (fun ω =>
        let h := hitTimes Q R n ω
        (-1 : ℝ) ^ h i * ψ (hitDiff h))| ≤ C/n

end SparseColours
