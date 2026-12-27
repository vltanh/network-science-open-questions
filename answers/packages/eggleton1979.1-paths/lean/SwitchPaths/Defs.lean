module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SwitchPaths

variable {I X : Type}

/-- A multiplicity is finite or countably infinite (`none`). -/
abbrev Stock (I X : Type) := (I → Option ℕ) × (X → Option ℕ)

/-- Connected components involved on one side of a switch.
The first coordinates count distinguished types. -/
abbrev Side (I X : Type) := (I → ℕ) × (X → ℕ)

/-- Attach the indicated components to an unchanged background. -/
def put (s : Stock I X) (a : Side I X) : Stock I X :=
  (fun i => (s.1 i).map (· + a.1 i), fun x => (s.2 x).map (· + a.2 x))

/-- Infinitely many copies of every undistinguished component type. -/
def display (X : Type) (n : I → ℕ) : Stock I X :=
  (fun i => some (n i), fun _ => none)

/-- One switch with a common remainder, omitting loops in the realization graph. -/
def Adj (R : Side I X → Side I X → Prop) (u v : Stock I X) : Prop :=
  u ≠ v ∧ ∃ s a b, R a b ∧ u = put s a ∧ v = put s b

/-- A walk using exactly the given number of steps. -/
def Walk {S : Type} (G : S → S → Prop) : ℕ → S → S → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, G x z ∧ Walk G n z y

variable [Fintype I]

/-- Increment a nonempty set of at most two distinct coordinates. -/
def Batch (b : I → ℕ) : Prop :=
  (∀ i, b i ≤ 1) ∧ 0 < ∑ i, b i ∧ (∑ i, b i) ≤ 2

/-- Local tests on the affected components of a reversible switching rule. -/
structure Rules (R : Side I X → Side I X → Prop) : Prop where
  reverse : ∀ {a b}, R a b → R b a
  budget : ∀ {a b}, R a b → (∑ i, a.1 i) ≤ 2
  twins : ∀ {a b}, R a b → ∀ i, 2 ≤ a.1 i → a.1 = b.1
  meeting : ∀ {a b}, R a b → ∀ i j, 0 < a.1 i → 0 < b.1 j → i = j
  supply : ∀ d, Batch d → ∃ a b, R a b ∧ a.1 = 0 ∧ b.1 = d

/-- A signed move increments a batch or reverses such an increment. -/
def Move (n m : I → ℕ) : Prop :=
  ∃ b, Batch b ∧ (m = n + b ∨ n = m + b)

/-- A coordinate takes one step per unit and the total throughput is two. -/
def load (d : I → ℕ) : ℕ :=
  max (univ.sup d) (((∑ i, d i) + 1) / 2)

/-- Positive and negative discrepancies have separate costs. -/
def cost (n m : I → ℕ) : ℕ := load (m - n) + load (n - m)

end SwitchPaths
-- END SHARED DEFINITIONS
