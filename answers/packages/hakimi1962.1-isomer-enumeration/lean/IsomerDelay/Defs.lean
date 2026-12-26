module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace IsomerDelay

abbrev Graph (V : Type*) := V → V → ℕ

variable {V : Type*}

structure Valid (X : Graph V) : Prop where
  symm : ∀ a b, X a b = X b a
  diag : ∀ a, X a a = 0

/-- An undirected edge, with both orientations in the incidence array. -/
def edge [DecidableEq V] (a b : V) : Graph V := fun i j =>
  (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

def Closed (X : Graph V) (s : V → Bool) : Prop :=
  ∀ a b, 0 < X a b → s a = s b

variable [Fintype V]

def degree (X : Graph V) (a : V) : ℕ := ∑ b, X a b

def mass (X : Graph V) : ℕ := ∑ a, degree X a

noncomputable def cuts (X : Graph V) : Finset (V → Bool) := by
  classical
  exact univ.filter (Closed X)

/-- A connected graph has only the constant closed cuts. -/
def Connected (X : Graph V) : Prop := ∀ s, Closed X s → ∀ a b, s a = s b

def gap (X Y : Graph V) : ℕ := mass (X - Y)

/-- Directed multiplicity removed and inserted by a small edit. -/
def Small (X Y : Graph V) (t : ℕ) : Prop :=
  gap X Y ≤ t ∧ gap Y X ≤ t

/-- Select an integral power of two, then allow a bounded unit correction. -/
def Packet (X Z : Graph V) : Prop :=
  ∃ k : ℕ, ∃ A B Y : Graph V, Valid A ∧ Valid B ∧ Valid Y ∧
    0 < mass A ∧ mass A ≤ 6 ∧ mass B ≤ 6 ∧ (2^k : ℕ) • A ≤ X ∧
    Y + (2^k : ℕ) • A = X + (2^k : ℕ) • B ∧ Small Y Z 12

/-- Every state of the walk must meet the fibre condition. -/
inductive Walk (P : Graph V → Prop) : ℕ → Graph V → Graph V → Prop
  | stop {n X} (ok : P X) : Walk P n X X
  | step {n X Y Z} (ok : P X) (move : Packet X Y) (tail : Walk P n Y Z) :
      Walk P (n+1) X Z

/-- The floor records copies which must remain present. -/
def Fibre (L : Graph V) (d : V → ℕ) (conn : Prop) (X : Graph V) : Prop :=
  Valid X ∧ L ≤ X ∧ degree X = d ∧ (conn → Connected X)

end IsomerDelay
