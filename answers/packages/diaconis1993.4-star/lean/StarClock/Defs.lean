module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarClock

variable {V : Type} [Fintype V] [DecidableEq V]

def Upper (k : ℕ) (β : ℝ) (f g : Finset V → ℝ) : Prop :=
  ∀ A : Finset V, A.card = k+1 →
    (k+1 : ℝ) * β * f A = ∑ i ∈ A, g (A.erase i)

def Lower (k l : ℕ) (D β : ℝ) (f g : Finset V → ℝ) : Prop :=
  ∀ B : Finset V, B.card = k →
    (D*β - (D-l)) * g B = ∑ i ∈ Bᶜ, f (insert i B)

def Mode (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ) : Prop :=
  ∃ f g : Finset V → ℝ, Upper k β f g ∧ Lower k l D β f g ∧
    ((∃ A : Finset V, A.card = k+1 ∧ f A ≠ 0) ∨
     (∃ B : Finset V, B.card = k ∧ g B ≠ 0))

def root (k l D : ℝ) :=
  (D-l+Real.sqrt ((D-l)^2 + 4*D*k*(l-1)/(k+1))) / (2*D)

def Second (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D b : ℝ) :=
  b < 1 ∧ Mode V k l D b ∧ ∀ β : ℝ, Mode V k l D β → β ≠ 1 → β ≤ b

end StarClock
-- END SHARED DEFINITIONS
