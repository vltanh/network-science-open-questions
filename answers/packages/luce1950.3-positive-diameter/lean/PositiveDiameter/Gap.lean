module

public import PositiveDiameter.Spine

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {n : ℕ} {P : Profile V n}

lemma count_filter (S T : Finset V) (p : V × V → Prop) [DecidablePred p] :
    ((S ×ˢ T).filter p).card = ∑ x ∈ S, ∑ y ∈ T, if p (x, y) then 1 else 0 := by
  rw [card_eq_sum_ones, sum_filter, sum_product]

@[expose] def jump (i j : ℕ) : ℕ := if i + 1 < j then 1 else 0

lemma before {j : ℕ} (hj : j ≤ n) :
    ∑ i ∈ range n, jump i (j + 1) = j := by
  have he : (range n).filter (fun i => i + 1 < j + 1) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hh := congrArg card he
  rw [card_range, card_eq_sum_ones, sum_filter] at hh
  exact hh

lemma after {i : ℕ} (hi : i < n) :
    ∑ j ∈ range n, jump i (j + 1) = n - 1 - i := by
  have he : (range n).filter (fun j => ¬ i + 1 < j + 1) = range (i + 1) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hh := (range n).card_filter_add_card_filter_not fun j => i + 1 < j + 1
  rw [he, card_range, card_range, card_eq_sum_ones, sum_filter] at hh
  unfold jump
  omega

private lemma stairs (n : ℕ) : (∑ j ∈ range n, j) = n * (n - 1) / 2 := by
  have hh : 2 * (∑ j ∈ range n, j) = n * (n - 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.add_sub_cancel, Nat.mul_add, ih]
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_sub_cancel]
        ring
  omega

lemma Profile.spine_jumps (P : Profile V n) (hn : 1 ≤ n) :
    (∑ x ∈ P.spine, ∑ y ∈ P.spine, jump (P.level x) (P.target y)) =
      n * (n - 1) / 2 := by
  have he := P.spine_sources hn (fun i => ∑ y ∈ P.spine, jump i (P.target y))
    (sum_eq_zero fun y _ => by have := (P.bounded y).2; simp [jump]; omega)
  rw [he, ← stairs n]
  have ht : ∀ i, ∑ y ∈ P.spine, jump i (P.target y) = ∑ j ∈ range n, jump i (j + 1) :=
    fun i => P.spine_targets hn (jump i) (by simp [jump])
  simp_rw [ht]
  rw [sum_comm]
  exact sum_congr rfl fun j hj => before (mem_range.mp hj).le

variable [Fintype V]

lemma Profile.extra_jumps {x : V} (hx : x ∈ P.extras) :
    (∑ v ∈ P.spine, jump (P.level x) (P.target v)) +
      (∑ u ∈ P.spine, jump (P.level u) (P.target x)) = n - 2 := by
  have hi := extra_inside hx
  have hn : 1 ≤ n := by omega
  have hs := P.spine_sources hn (fun i => jump i (P.level x)) (by simp [jump]; omega)
  have ht := P.spine_targets hn (jump (P.level x)) (by simp [jump])
  rw [(internal hi).2.2, ht, hs, after hi.2]
  have hh := before (n := n) (j := P.level x - 1) (by omega)
  rw [Nat.sub_add_cancel hi.1] at hh
  omega

lemma Profile.gap_sum (P : Profile V n) :
    P.gaps.card = ∑ x ∈ P.extras, ∑ y ∈ P.extras, jump (P.level x) (P.target y) := by
  unfold gaps
  rw [count_filter]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y hy => ?_
  rw [(internal (extra_inside hy)).2.2]
  rfl

theorem jumps (P : Profile V n) (hn : 1 ≤ n) :
    (∑ x, ∑ y, jump (P.level x) (P.target y)) =
    n * (n - 1) / 2 + (n - 2) * P.extras.card + P.gaps.card := by
  let a := fun x y => jump (P.level x) (P.target y)
  have hs : ∀ x, ∑ y, a x y = (∑ y ∈ P.spine, a x y) + ∑ y ∈ P.extras, a x y :=
    fun x => (sum_add_sum_compl P.spine (a x)).symm
  have hx := P.spine_jumps hn
  have ht := sum_const_nat (s := P.extras)
    (f := fun x => (∑ v ∈ P.spine, a x v) + (∑ u ∈ P.spine, a u x))
    (m := n - 2) (fun _ h => Profile.extra_jumps h)
  rw [sum_add_distrib, mul_comm] at ht
  change (∑ x, ∑ y, a x y) = _
  rw [← sum_add_sum_compl P.spine]
  simp_rw [hs]
  rw [sum_add_distrib, sum_add_distrib, sum_comm (s := P.spine) (t := P.extras),
    P.gap_sum]
  unfold a at ht ⊢
  unfold Profile.extras at ht ⊢
  omega

end PositiveDiameter
