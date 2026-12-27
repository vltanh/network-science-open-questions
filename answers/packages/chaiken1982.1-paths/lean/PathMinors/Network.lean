module

public import PathMinors.Avoid

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

variable {I J : Type} [Fintype I] [Fintype J]

theorem from_left (C : Matrix I J R) (F : Finset (Layer I J)) (x : I) (j : J)
    (hx : src x ∉ F) :
    avoid (network C) F (src x) (dst j) =
      ∑ b : Bool, avoid (network C) (insert (src x) F) (gate b) (dst j) := by
  rw [avoid_step _ hx (by simp [src, dst])]
  simp [Fintype.sum_sum_type, network, src, gate]

theorem from_gate (C : Matrix I J R) (F : Finset (Layer I J)) (b : Bool) (j : J)
    (hb : gate b ∉ F) :
    avoid (network C) F (gate b) (dst j) =
      ∑ y, avoid (network C) (insert (gate b) F) (dst y) (dst j) := by
  rw [avoid_step _ hb (by simp [gate, dst])]
  simp [Fintype.sum_sum_type, network, dst, gate]

theorem from_right (C : Matrix I J R) (F : Finset (Layer I J)) (y j : J)
    (hy : dst y ∉ F) (ne : y ≠ j) :
    avoid (network C) F (dst y) (dst j) =
      ∑ x, C x y * avoid (network C) (insert (dst y) F) (src x) (dst j) := by
  rw [avoid_step _ hy (by simp [dst, ne])]
  simp [Fintype.sum_sum_type, network, src, dst]

theorem both_used (C : Matrix I J R) (F : Finset (Layer I J)) (used : ∀ b, gate b ∈ F)
    (x : I) (j : J) : avoid (network C) F (src x) (dst j) = 0 := by
  by_cases h : src x ∈ F
  · exact avoid_forbidden _ h _
  rw [from_left _ _ _ _ h]
  exact sum_eq_zero (fun b _ => avoid_forbidden _ (mem_insert_of_mem (used b)) _)

theorem last_gate (C : Matrix I J R) (F : Finset (Layer I J)) (b : Bool) (j : J)
    (enter : gate b ∉ F) (other : gate (!b) ∈ F) (fresh : dst j ∉ F) :
    avoid (network C) F (gate b) (dst j) = 1 := by
  rw [from_gate _ _ _ _ enter, sum_eq_single j]
  · exact avoid_self _ (by simpa [gate, dst] using fresh)
  · intro y _ ne
    by_cases a : dst y ∈ insert (gate b) F
    · exact avoid_forbidden _ a _
    rw [from_right _ _ _ _ a ne]
    have used (c : Bool) : gate c ∈ insert (dst y) (insert (gate b) F) := by
      apply mem_insert_of_mem
      rcases Bool.eq_or_eq_not c b with rfl | h
      · exact mem_insert_self _ _
      · rw [h]; exact mem_insert_of_mem other
    simp_rw [both_used _ _ used, mul_zero, sum_const_zero]
  · simp

theorem other_gate (C : Matrix I J R) (F : Finset (Layer I J)) (b : Bool)
    (x : I) (j : J) (enter : src x ∉ F) (used : gate b ∈ F)
    (free : gate (!b) ∉ F) (fresh : dst j ∉ F) :
    avoid (network C) F (src x) (dst j) = 1 := by
  rw [from_left _ _ _ _ enter, sum_eq_single (!b)]
  · apply last_gate
    · simpa [src, gate] using free
    · rw [Bool.not_not]; exact mem_insert_of_mem used
    · simpa [src, dst] using fresh
  · intro a _ ne
    have h : a = b := (Bool.eq_or_eq_not a b).resolve_right ne
    rw [h]; exact avoid_forbidden _ (mem_insert_of_mem used) _
  · simp

theorem middle_right (C : Matrix I J R) (i : I) (y j : J) (b : Bool) (ne : y ≠ j) :
    avoid (network C) {gate b, src i} (dst y) (dst j) =
      ∑ x ∈ univ.erase i, C x y := by
  rw [from_right _ _ _ _ (by simp [gate, src, dst]) ne]
  rw [← add_sum_erase _ _ (mem_univ i)]
  rw [avoid_forbidden _ (by simp : src i ∈ insert (dst y) ({gate b, src i} : Finset (Layer I J))),
    mul_zero, zero_add]
  apply sum_congr rfl
  intro x hx
  have neq := (mem_erase.mp hx).1
  rw [other_gate _ _ b x j (by simp [src, dst, gate, neq]) (by simp)
    (by simp [gate, dst, src]) (by simp [dst, src, gate, ne.symm]), mul_one]

theorem first_gate (C : Matrix I J R) (i : I) (j : J) (b : Bool) :
    avoid (network C) {src i} (gate b) (dst j) =
      1 + ∑ y ∈ univ.erase j, ∑ x ∈ univ.erase i, C x y := by
  rw [from_gate _ _ _ _ (by simp [gate, src]), ← add_sum_erase _ _ (mem_univ j),
    avoid_self _ (by simp [gate, src, dst])]
  congr 1
  exact sum_congr rfl fun y hy => middle_right C i y j b (mem_erase.mp hy).1

/-- The transfer counts direct passages and excursions through both gates. See `lem:transfer`. -/
theorem two_gates (C : Matrix I J R) (i : I) (j : J) :
    transfer C i j = 2 * (1 + ∑ y ∈ univ.erase j, ∑ x ∈ univ.erase i, C x y) := by
  rw [transfer, Matrix.submatrix_apply, ← avoid_empty, from_left _ _ _ _ (by simp),
    Fintype.sum_bool, insert_empty_eq, first_gate, first_gate, two_mul]

end PathMinors
