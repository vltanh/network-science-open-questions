module

public import BridgeRange.Partition

public section

open Finset BridgeRange

namespace BridgeRangeChallenge

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S : Finset V} {k : ℕ}

/-- Existence of a connected bridgeless realization. -/
theorem bridgeless_iff (size : 2 ≤ S.card) :
    (∃ E, Realizes d S E ∧ Robust E S) ↔ Balanced d S ∧ ∀ x ∈ S, 2 ≤ d x := by
  exact BridgeRange.bridgeless_iff size

/-- Numerical test for each attainable bridge count. -/
theorem spectrum :
    Attains d S k ↔ ∃ p, Plan (Good d) S (2*k) p ∧ k + nz k ≤ p := by
  exact BridgeRange.spectrum

/-- Minimum over all realizations, allowing disconnected graphs. -/
theorem minimum_count (bal : Balanced d S) :
    Attains d S (minimumCount d S) ∧ ∀ j, Attains d S j → minimumCount d S ≤ j := by
  exact BridgeRange.minimum_count bal

/-- A larger singleton can replace a smaller vertex inside a block. -/
theorem exchange {A : Finset V} {x y : V} (good : Good d A k) (hx : x ∈ A)
    (hy : y ∉ A) (le : d x ≤ d y) :
    Good d (insert y (A.erase x)) (k + (d y - d x)) := by
  exact BridgeRange.exchange good hx hy le

/-- The bridge threshold on separated degrees is a matching problem. -/
theorem matching {T : Finset ℕ} (pos : 0 < k) (cnt : T.card = 3*k)
    (large : ∀ x ∈ T, 8*k < x)
    (gap : ∀ x ∈ T, ∀ y ∈ T, x < y → x + 8*k < y)
    (targets : (T.filter fun x ↦ x % 2 = 1).card = k)
    (sum : (∑ x ∈ T, x) + k = 2 * ∑ x ∈ T.filter (fun x ↦ x % 2 = 1), x) :
    (∃ t, k ≤ t ∧ Attains id (insert k T) t) ↔ Groups T k := by
  exact BridgeRange.matching pos cnt large gap targets sum

/-- A cut test for the existence of a realization with a bridge. -/
theorem some_bridge (pos : ∀ x ∈ S, 0 < d x) :
    (∃ t, 0 < t ∧ Attains d S t) ↔
      ∃ A B, S = A ∪ B ∧ Disjoint A B ∧ Side d A ∧ Side d B := by
  exact BridgeRange.some_bridge pos

/-- The zero versus one bridge gap with two odd hubs. -/
theorem partition_gap {x y : V} (hx : x ∉ S) (hy : y ∉ S) (ne : x ≠ y)
    (left : d x = 2*k+1) (right : d y = 2*k+1)
    (rest : ∀ v ∈ S, 2 ≤ d v ∧ d v % 2 = 0) (sum : ∑ v ∈ S, d v = 4*k) :
    (∀ j, Attains d (insert x (insert y S)) j → j ≤ 1) ∧
    (Attains d (insert x (insert y S)) 1 ↔ ∃ A ⊆ S, (∑ v ∈ A, d v) = 2*k) := by
  exact BridgeRange.partition_gap hx hy ne left right rest sum

end BridgeRangeChallenge
