module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace WideFlow

def edge {V : Type} (X : V → Bool) (e : V × V) : ℤ :=
  if X e.1 = X e.2 then 0 else 1

def cut {V : Type} (E : Finset (V × V)) (X : V → Bool) : ℤ :=
  ∑ e ∈ E, edge X e

def switch {V : Type} [DecidableEq V] (X : V → Bool) (C : Finset V) : V → Bool :=
  fun v => if v ∈ C then !(X v) else X v

def boundary {V : Type} [DecidableEq V] (C : Finset V) (e : V × V) : ℤ :=
  if (e.1 ∈ C ↔ e.2 ∈ C) then 0 else 1

def closedError {V : Type} (A Y : V → Bool) (C : Finset V) (e : V × V) : Prop :=
  (e.1 ∈ C → Y e.1 ≠ A e.1) ∧ (e.2 ∈ C → Y e.2 ≠ A e.2) ∧
  (e.1 ∈ C → e.2 ∉ C → Y e.2 = A e.2) ∧
  (e.2 ∈ C → e.1 ∉ C → Y e.1 = A e.1)

def stable {V : Type} [DecidableEq V] (E : Finset (V × V)) (Y : V → Bool) : Prop :=
  ∀ C, 4 * (cut E Y - cut E (switch Y C)) ≤ (C.card : ℤ)

def masks {V : Type} (R : V → V → Prop) (P : Finset V) (X : Finset V) :=
  ∀ v ∈ X, ∀ w ∈ P, R v w → w ∈ X

end WideFlow
-- END SHARED DEFINITIONS
