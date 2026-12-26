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

open ComponentRange
namespace ComponentRangeChallenge

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S : Finset V} {k : ℕ}

/-- Hakimi's connected realization criterion on labeled vertices. -/
theorem connected_iff (pos : ∀ x ∈ S, 0 < d x) :
    (∃ E, Realizes d S E ∧ Component E S) ↔ Full d S := by sorry

/-- An exact criterion for every attainable component count. -/
theorem spectrum (pos : ∀ x ∈ S, 0 < d x) :
    Attains d S k ↔ Packed (Balanced d) S k ∧ S.card ≤ edges d S + k := by sorry

/-- The lower endpoint is attained, and there are no missing intermediate counts. -/
theorem interval (bal : Balanced d S) (hi : Attains d S k) (j : ℕ) :
    max 1 (S.card - edges d S) ≤ j → j ≤ k → Attains d S j := by sorry

/-- A partition bound suffices to construct a realization with at least that many components. -/
theorem at_least (pos : ∀ x ∈ S, 0 < d x) (hk : 0 < k) :
    (∃ t, k ≤ t ∧ Attains d S t) ↔ Packed (Balanced d) S k := by sorry

/-- The largest balanced partition gives the upper endpoint. -/
theorem extrema (bal : Balanced d S) :
    ∃ M, Packed (Balanced d) S M ∧ (∀ t, Packed (Balanced d) S t → t ≤ M) ∧
      ∀ j, Attains d S j ↔ max 1 (S.card - edges d S) ≤ j ∧ j ≤ M := by sorry

/-- Take the block containing any specified vertex first. -/
theorem peel {x : V} (hx : x ∈ S) :
    Packed (Balanced d) S (k+1) ↔
      ∃ A ⊆ S, x ∈ A ∧ Balanced d A ∧ Packed (Balanced d) (S \ A) k := by sorry

/-- Exchanging equal entries across disjoint blocks leaves a balanced remainder. -/
theorem exchange {A B : Finset V} {x y : V} (ha : Balanced d A) (hb : Balanced d B)
    (dis : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) (eq : d x = d y) :
    Balanced d {x,y} ∧ Balanced d (A.erase x ∪ B.erase y) := by sorry

/-- The tight case of the distinct-degree bound is an exact matching problem. -/
theorem matching {T : Finset ℕ} (pos : ∀ x ∈ T, 0 < x) (cnt : T.card = 3*k)
    (targets : (T.filter fun x ↦ x % 2 = 0).card = k)
    (sum : (∑ x ∈ T, x) = 2 * ∑ x ∈ T.filter (fun x ↦ x % 2 = 0), x) :
    (∃ t, k ≤ t ∧ Attains id T t) ↔ Packed SumTriple T k := by sorry

/-- Every attainable count obeys the cardinality and parity inequalities. -/
theorem parity_bound (pos : ∀ x ∈ S, 0 < d x) (a : Attains d S k) :
    6*k + (residual d S).card ≤ 3*S.card ∧
    4*k + (residualOdd d S).card ≤ 2*S.card := by sorry

/-- For a small degree range the inequalities give the exact spectrum. -/
theorem narrow (bal : Balanced d S) (range : ∀ x ∈ S, ∀ y ∈ S, d x ≤ 2*d y + 1) :
    Attains d S k ↔ max 1 (S.card - edges d S) ≤ k ∧
      6*k + (residual d S).card ≤ 3*S.card ∧
      4*k + (residualOdd d S).card ≤ 2*S.card := by sorry

end ComponentRangeChallenge
