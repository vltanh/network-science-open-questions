module

public import ComponentRange.Parity

public section

open Finset ComponentRange

namespace ComponentRangeChallenge

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {S : Finset V} {k : ℕ}

/-- Hakimi's connected realization criterion on labeled vertices. -/
theorem connected_iff (pos : ∀ x ∈ S, 0 < d x) :
    (∃ E, Realizes d S E ∧ Component E S) ↔ Full d S := by
  exact ComponentRange.connected_iff pos

/-- An exact criterion for every attainable component count. -/
theorem spectrum (pos : ∀ x ∈ S, 0 < d x) :
    Attains d S k ↔ Packed (Balanced d) S k ∧ S.card ≤ edges d S + k := by
  exact ComponentRange.spectrum pos

/-- The lower endpoint is attained, and there are no missing intermediate counts. -/
theorem interval (bal : Balanced d S) (hi : Attains d S k) (j : ℕ) :
    max 1 (S.card - edges d S) ≤ j → j ≤ k → Attains d S j := by
  exact ComponentRange.interval bal hi j

/-- A partition bound suffices to construct a realization with at least that many components. -/
theorem at_least (pos : ∀ x ∈ S, 0 < d x) (hk : 0 < k) :
    (∃ t, k ≤ t ∧ Attains d S t) ↔ Packed (Balanced d) S k := by
  exact ComponentRange.at_least pos hk

/-- The largest balanced partition gives the upper endpoint. -/
theorem extrema (bal : Balanced d S) :
    ∃ M, Packed (Balanced d) S M ∧ (∀ t, Packed (Balanced d) S t → t ≤ M) ∧
      ∀ j, Attains d S j ↔ max 1 (S.card - edges d S) ≤ j ∧ j ≤ M := by
  exact ComponentRange.extrema bal

/-- Take the block containing any specified vertex first. -/
theorem peel {x : V} (hx : x ∈ S) :
    Packed (Balanced d) S (k+1) ↔
      ∃ A ⊆ S, x ∈ A ∧ Balanced d A ∧ Packed (Balanced d) (S \ A) k := by
  exact ComponentRange.peel hx

/-- Exchanging equal entries across disjoint blocks leaves a balanced remainder. -/
theorem exchange {A B : Finset V} {x y : V} (ha : Balanced d A) (hb : Balanced d B)
    (dis : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) (eq : d x = d y) :
    Balanced d {x,y} ∧ Balanced d (A.erase x ∪ B.erase y) := by
  exact ComponentRange.exchange ha hb dis hx hy eq

/-- The tight case of the distinct-degree bound is an exact matching problem. -/
theorem matching {T : Finset ℕ} (pos : ∀ x ∈ T, 0 < x) (cnt : T.card = 3*k)
    (targets : (T.filter fun x ↦ x % 2 = 0).card = k)
    (sum : (∑ x ∈ T, x) = 2 * ∑ x ∈ T.filter (fun x ↦ x % 2 = 0), x) :
    (∃ t, k ≤ t ∧ Attains id T t) ↔ Packed SumTriple T k := by
  exact ComponentRange.matching pos cnt targets sum

/-- Every attainable count obeys the cardinality and parity inequalities. -/
theorem parity_bound (pos : ∀ x ∈ S, 0 < d x) (a : Attains d S k) :
    6*k + (residual d S).card ≤ 3*S.card ∧
    4*k + (residualOdd d S).card ≤ 2*S.card := by
  exact ComponentRange.parity_bound pos a

/-- For a small degree range the inequalities give the exact spectrum. -/
theorem narrow (bal : Balanced d S) (range : ∀ x ∈ S, ∀ y ∈ S, d x ≤ 2*d y + 1) :
    Attains d S k ↔ max 1 (S.card - edges d S) ≤ k ∧
      6*k + (residual d S).card ≤ 3*S.card ∧
      4*k + (residualOdd d S).card ≤ 2*S.card := by
  exact ComponentRange.narrow bal range

end ComponentRangeChallenge
