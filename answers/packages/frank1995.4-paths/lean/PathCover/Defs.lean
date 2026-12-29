module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PathCover

variable {V : Type} [Fintype V]

abbrev Box (V : Type) := Finset V × Finset V
abbrev Arc (V : Type) := V → V → Prop

def spanOf (p : Box V) := #p.1 + #p.2

def EmptyOn (G : Arc V) (p : Box V) :=
  ∀ x ∈ p.1, ∀ y ∈ p.2, x ≠ y ∧ ¬ G x y

def Gap (G : Arc V) (p : Box V) :=
  p.1.Nonempty ∧ p.2.Nonempty ∧ EmptyOn G p

def Bound (G : Arc V) (m : ℕ) :=
  ∀ p, Gap G p → spanOf p ≤ m

def Tight (G : Arc V) (m : ℕ) (p : Box V) :=
  Gap G p ∧ spanOf p = m

def Before (p q : Box V) := p.1 ⊆ q.1 ∧ q.2 ⊆ p.2

def Touch (p q : Box V) := (p.1 ∩ q.1).Nonempty ∧ (p.2 ∩ q.2).Nonempty
def Compat (p q : Box V) := Touch p q → Before p q ∨ Before q p
def low (p q : Box V) : Box V := (p.1 ∩ q.1, p.2 ∪ q.2)
def high (p q : Box V) : Box V := (p.1 ∪ q.1, p.2 ∩ q.2)

def Closed (S : Finset (Box V)) :=
  ∀ p ∈ S, ∀ q ∈ S, Touch p q → low p q ∈ S ∧ high p q ∈ S

def Nested (S : Finset (Box V)) := ∀ p ∈ S, ∀ q ∈ S, Compat p q

def Hit (f : Equiv.Perm V) (p : Box V) := ∃ x ∈ p.1, f x ∈ p.2
def Covers (f : Equiv.Perm V) (S : Finset (Box V)) := ∀ p ∈ S, Hit f p

def Link (x y : V ⊕ Box V) : Prop :=
  match x, y with
  | .inl _, .inl _ => True
  | .inl a, .inr q => a ∈ q.1
  | .inr p, .inl b => b ∈ p.2
  | .inr p, .inr q => p ≠ q ∧ Before p q

def Live (S : Finset (Box V)) : V ⊕ Box V → Prop
  | .inl _ => True
  | .inr p => p ∈ S

def Route (S : Finset (Box V)) (f : Equiv.Perm (V ⊕ Box V)) :=
  ∀ x, if Live S x then Live S (f x) ∧ Link x (f x) else f x = x

def Cuts (H : Arc V) (p : Box V) := ∃ x ∈ p.1, ∃ y ∈ p.2, H x y

def Spans (G H : Arc V) (m : ℕ) := ∀ p, Tight G m p → Cuts H p

def Fresh (G H : Arc V) := ∀ x y, H x y → x ≠ y ∧ ¬ G x y

def Linear (H : Arc V) :=
  (∀ x y z w, H x y → H x z → H x w → y = z ∨ y = w ∨ z = w) ∧
  (∀ S : Finset V, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, H x y → H x z → y = z)

def Short (H : Arc V) (m : ℕ) :=
  ∀ (n : ℕ) (x : ℕ → V), (∀ i ≤ n, H (x i) (x (i+1))) →
    (∀ i < n, x i ≠ x (i+2)) → n+1 < m

def Raises (G H : Arc V) (k : ℕ) :=
  ∀ p, Gap (fun x y => G x y ∨ H x y) p → spanOf p + (k+1) ≤ Fintype.card V

end PathCover
-- END SHARED DEFINITIONS
