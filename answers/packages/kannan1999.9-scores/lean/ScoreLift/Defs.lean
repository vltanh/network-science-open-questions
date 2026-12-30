module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ScoreLift

abbrev Arcs (V : Type) := V → V → Bool

def Tournament {V : Type} (F : Arcs V) : Prop :=
  (∀ x, F x x = false) ∧ (∀ x y, x ≠ y → F y x = !(F x y))

def wins {V : Type} [Fintype V] (F : Arcs V) (x : V) : ℕ :=
  ∑ y, (F x y).toNat

abbrev Fiber {V : Type} [Fintype V] (s : V → ℕ) :=
  {F : Arcs V // Tournament F ∧ wins F = s}

def stable {V G : Type} (τ : G → V → V) (F : Arcs V) : Prop :=
  ∀ g x y, F (τ g x) (τ g y) = F x y

abbrev Fixed {V G : Type} [Fintype V] (s : V → ℕ) (τ : G → V → V) :=
  {F : Fiber s // stable τ F.val}

def half (n : ℕ) := (n-1)/2

abbrev Cyclic (n : ℕ) [NeZero n] :=
  {D : Fin n → Bool // D 0 = false ∧ ∀ d, d ≠ 0 → D (-d) = !(D d)}

def regular (n : ℕ) : Fin n → ℕ := fun _ => half n

def orderWins (m : ℕ) : Arcs (Fin m) := fun i j => decide (j < i)

variable {m l p : ℕ}

abbrev Sheet (m l : ℕ) := Fin m → Fin l → Bool

def rows (X : Sheet m l) (i : Fin m) := ∑ j, (X i j).toNat

def cols (X : Sheet m l) (j : Fin l) := ∑ i, (X i j).toNat

abbrev Tables (r : Fin m → ℕ) (c : Fin l → ℕ) :=
  {X : Sheet m l // rows X = r ∧ cols X = c}

abbrev Players (m l p : ℕ) := Fin m ⊕ (Fin l × Fin p)

def query (p : ℕ) (r : Fin m → ℕ) (c : Fin l → ℕ) : Players m l p → ℕ
  | .inl i => i.val + p * r i
  | .inr (j,_) => half p + p * half l + (m - c j)

variable [NeZero p]

def rotate (m : ℕ) (g : Fin l → Fin p) : Players m l p → Players m l p
  | .inl i => .inl i
  | .inr (j,a) => .inr (j,a + g j)

def build (R : Arcs (Fin m)) (C : Arcs (Fin l)) (X : Sheet m l)
    (D : Fin l → Cyclic p) : Arcs (Players m l p)
  | .inl i, .inl k => R i k
  | .inl i, .inr (j,_) => X i j
  | .inr (j,_), .inl i => !(X i j)
  | .inr (j,a), .inr (k,b) => if j = k then (D j).val (b-a) else C j k

end ScoreLift
-- END SHARED DEFINITIONS
