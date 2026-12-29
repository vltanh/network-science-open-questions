module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CubicOrbits

def placement (a b v z : ℕ) :=
  (a + (b + (v + z))).choose a * (b + (v + z)).choose b *
    ((v + z).choose v * v.factorial)

def Weight (r : ℕ → ℚ) (w : ℕ → ℚ) (s : Finset ℕ) :=
  ∑ i ∈ s, r i * w i

def chain (w : ℕ → ℚ) (q : ℕ → ℚ) (n : ℕ) :=
  ∏ i ∈ range n, w i * q (i+1) / q i

end CubicOrbits
-- END SHARED DEFINITIONS
