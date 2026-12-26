module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

open Finset

namespace ComponentRange

variable {V : Type*} [DecidableEq V]

/-- An edge list records multiplicities. Endpoint order has no significance. -/
def degree (E : List (V × V)) (x : V) : ℕ :=
  (E.map fun e ↦ (if e.1 = x then 1 else 0) + (if e.2 = x then 1 else 0)).sum

def Within (E : List (V × V)) (S : Finset V) : Prop :=
  ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2

def Realizes (d : V → ℕ) (S : Finset V) (E : List (V × V)) : Prop :=
  Within E S ∧ ∀ x ∈ S, degree E x = d x

/-- No edge has just one endpoint in S. -/
def Closed (E : List (V × V)) (S : Finset V) : Prop :=
  ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S

/-- A component is an inclusion-minimal nonempty set with no edge leaving it. -/
def Component (E : List (V × V)) (S : Finset V) : Prop :=
  S.Nonempty ∧ Closed E S ∧ ∀ A ⊆ S, A.Nonempty → Closed E A → A = S

noncomputable def components (E : List (V × V)) (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter (Component E)

def Attains (d : V → ℕ) (S : Finset V) (k : ℕ) : Prop :=
  ∃ E, Realizes d S E ∧ (components E S).card = k

def edges (d : V → ℕ) (S : Finset V) : ℕ := (∑ v ∈ S, d v) / 2

/-- A nonempty block of positive degrees, of even sum, with no dominant entry. -/
def Balanced (d : V → ℕ) (S : Finset V) : Prop :=
  S.Nonempty ∧ (∀ x ∈ S, 0 < d x) ∧ (∑ x ∈ S, d x) = 2 * edges d S ∧
    ∀ x ∈ S, d x ≤ edges d S

def Full (d : V → ℕ) (S : Finset V) : Prop :=
  Balanced d S ∧ S.card ≤ edges d S + 1

/-- S splits into k disjoint sets, each satisfying P. -/
def Packed (P : Finset V → Prop) : Finset V → ℕ → Prop
  | S, 0 => S = ∅
  | S, k + 1 => ∃ A B, S = A ∪ B ∧ Disjoint A B ∧ P A ∧ Packed P B k

/-- Two distinct positive odd summands and their sum. -/
def SumTriple (A : Finset ℕ) : Prop :=
  ∃ i j : ℕ, i % 2 = 1 ∧ j % 2 = 1 ∧ i ≠ j ∧ A = {i,j,i+j}

/-- Degree values whose multiplicity in S is odd. -/
def residual (d : V → ℕ) (S : Finset V) : Finset ℕ :=
  (S.image d).filter fun v ↦ (S.filter fun x ↦ d x = v).card % 2 = 1

/-- Odd degree values whose multiplicity in S is odd. -/
def residualOdd (d : V → ℕ) (S : Finset V) : Finset ℕ :=
  (residual d S).filter fun v ↦ v % 2 = 1

end ComponentRange
