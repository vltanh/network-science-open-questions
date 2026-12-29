module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PortParity

abbrev Bit := ZMod 2

def atHit {E : Type} (A : ℕ → (E → Bit) → Bit)
    (δ : ℕ → Bit) (x : E → Bit) (s : Bit) (i : ℕ) := s + A i x + δ i

def evades {E : Type} (A : ℕ → (E → Bit) → Bit) (δ : ℕ → Bit) (t : ℕ) :=
  ∃ (x : E → Bit) (s : Bit), ∀ i ≤ t, atHit A δ x s i = 1

def char (z : Bit) : ℚ := if z = 0 then 1 else -1

def dot {E : Type} [Fintype E] (x y : E → Bit) : Bit := ∑ e, x e * y e

end PortParity
-- END SHARED DEFINITIONS
