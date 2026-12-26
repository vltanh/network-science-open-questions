module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset

namespace BridgeRange

variable {V : Type*} [DecidableEq V]

/-- An edge list records multiplicities. Endpoint order has no significance. -/
def degree (E : List (V × V)) (x : V) : ℕ :=
  (E.map fun e ↦ (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)).sum

def Within (E : List (V × V)) (S : Finset V) : Prop :=
  ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

def Realizes (d : V → ℕ) (S : Finset V) (E : List (V × V)) : Prop :=
  Within E S ∧ ∀ x ∈ S, degree E x = d x

def cross (f : V → Bool) (e : V × V) : ℕ := if f e.1 = f e.2 then 0 else 1

def cut (E : List (V × V)) (f : V → Bool) : ℕ :=
  (E.map (cross f)).sum

/-- A bridge is an edge that is the sole occurrence crossing a cut. -/
def Bridge (E : List (V × V)) (e : V × V) : Prop :=
  ∃ f, cross f e = 1 ∧ cut E f = 1

noncomputable def bridges (E : List (V × V)) : ℕ := by
  classical
  exact (E.map fun e ↦ if Bridge E e then 1 else 0).sum

def Robust (E : List (V × V)) (S : Finset V) : Prop :=
  ∀ f : V → Bool, ∀ x ∈ S, ∀ y ∈ S, f x ≠ f y → 2 ≤ cut E f

def Attains (d : V → ℕ) (S : Finset V) (k : ℕ) : Prop :=
  ∃ E, Realizes d S E ∧ bridges E = k

def edges (d : V → ℕ) (S : Finset V) : ℕ := (∑ v ∈ S, d v) / 2

def Balanced (d : V → ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, 0 < d x) ∧ (∑ x ∈ S, d x) = 2 * edges d S ∧
    ∀ x ∈ S, d x ≤ edges d S

/-- A block with b ends of bridges and e internal edges. -/
def Good (d : V → ℕ) (A : Finset V) (b : ℕ) : Prop :=
  (∃ x, A = {x} ∧ d x = b) ∨
    (2 ≤ A.card ∧ (∀ x ∈ A, 2 ≤ d x) ∧ ∃ e, (∑ x ∈ A, d x) = 2*e+b ∧
      A.card ≤ e ∧ ∀ x ∈ A, d x ≤ e+b)

def nz (n : ℕ) : ℕ := if n = 0 then 0 else 1

/-- A disjoint partition with total b and p blocks of positive weight. -/
inductive Plan (P : Finset V → ℕ → Prop) : Finset V → ℕ → ℕ → Prop where
  | nil : Plan P ∅ 0 0
  | cons {A B : Finset V} {u v p : ℕ} (dis : Disjoint A B)
      (head : P A u) (tail : Plan P B v p) : Plan P (A ∪ B) (u+v) (nz u+p)

def leaves (d : V → ℕ) (S : Finset V) : ℕ := (S.filter (fun x ↦ d x = 1)).card

/-- Largest degree at a nonleaf, with zero for an empty maximum. -/
def peak (d : V → ℕ) (S : Finset V) : ℕ :=
  (S.filter fun x ↦ 2 ≤ d x).sup d

def minimumCount (d : V → ℕ) (S : Finset V) : ℕ :=
  max ((leaves d S + 1) / 2) (peak d S + leaves d S - edges d S)

/-- Triples of distinct degrees with two even entries and one odd target. -/
def Triple (A : Finset ℕ) : Prop :=
  ∃ x y : ℕ, x % 2 = 0 ∧ y % 2 = 0 ∧ x ≠ y ∧ A = {x,y,x+y+1}

def Groups : Finset ℕ → ℕ → Prop
  | S, 0 => S = ∅
  | S, k + 1 => ∃ A B, S = A ∪ B ∧ Disjoint A B ∧ Triple A ∧ Groups B k

/-- An odd degree sum that becomes realizable on reducing a largest degree by one. -/
def Side (d : V → ℕ) (S : Finset V) : Prop :=
  ∃ r, (∑ x ∈ S, d x) = 2*r+1 ∧ ∀ x ∈ S, d x ≤ r+1

end BridgeRange
