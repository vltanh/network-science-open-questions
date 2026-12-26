module

public import IsomerDelay.Complete
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable {I : Type*} {s : Finset I} {h L H M : ℕ}
    {lo hi U R : I → ℕ}

theorem box (bounds : ∀ i ∈ s, lo i ≤ hi i) :
    (∃ f : I → ℕ, (∀ i ∈ s, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ s, f i = h) ↔
    ∑ i ∈ s, lo i ≤ h ∧ h ≤ ∑ i ∈ s, hi i := by
  classical
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨sum_le_sum (fun i hi => (hf i hi).1), sum_le_sum (fun i hi => (hf i hi).2)⟩
  induction s using Finset.induction_on generalizing h with
  | empty =>
    intro b
    simp at b
    exact ⟨lo, by simp, by simpa using b.symm⟩
  | @insert a s ha ih =>
    have l : lo a ≤ hi a := bounds a (mem_insert_self _ _)
    have fit : ∑ i ∈ s, lo i ≤ ∑ i ∈ s, hi i :=
      sum_le_sum fun i h => bounds i (mem_insert_of_mem h)
    intro b
    simp only [sum_insert ha] at b
    let k := max (lo a) (h - ∑ i ∈ s, hi i)
    obtain ⟨f,hf,sf⟩ := ih (h := h-k) (fun i h => bounds i (mem_insert_of_mem h)) (by unfold k; omega)
    refine ⟨fun i => if i = a then k else f i, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp only [ite_true]
        unfold k
        omega
      · have ne : i ≠ a := fun e => ha (e ▸ hi)
        simp only [ite_eq_right ne]
        exact hf i hi
    · rw [sum_insert ha, ite_eq_left (rfl : a = a)]
      have sum : (∑ i ∈ s, if i = a then k else f i) = ∑ i ∈ s, f i :=
        sum_congr rfl (fun i hi => ite_eq_right (fun e : i = a => ha (e ▸ hi)))
      rw [sum, sf]
      unfold k
      omega

/-- The main group has range [L,H]. Each selected optional group must
receive a positive amount. -/
theorem group_box (bounds : L ≤ H) (pos : ∀ i ∈ s, 1 ≤ U i) :
    (∃ x, L ≤ x ∧ x ≤ H ∧ ∃ f : I → ℕ,
      (∀ i ∈ s, 1 ≤ f i ∧ f i ≤ U i) ∧ x + ∑ i ∈ s, f i = h) ↔
    L + s.card ≤ h ∧ h ≤ H + ∑ i ∈ s, U i := by
  have one : ∑ _i ∈ s, 1 = s.card := by simp
  constructor
  · rintro ⟨x,xl,xu,f,hf,rfl⟩
    refine ⟨Nat.add_le_add xl ?_,Nat.add_le_add xu (sum_le_sum (fun i hi => (hf i hi).2))⟩
    rw [← one]
    exact sum_le_sum fun i hi => (hf i hi).1
  · intro hs
    have le : s.card ≤ ∑ i ∈ s, U i := by rw [← one]; exact sum_le_sum pos
    let x := max L (h - ∑ i ∈ s, U i)
    obtain ⟨f,ok,eq⟩ := (box (lo := fun _ => 1) (hi := U) (h := h-x) pos).mpr
      (by rw [one]; unfold x; omega)
    exact ⟨x,by unfold x; omega, by unfold x; omega, f, ok, by rw [eq]; unfold x; omega⟩

theorem greedy_sum [DecidableEq I] (w : I → ℕ) {u v : Finset I}
    (le : u.card ≤ v.card) (top : ∀ i ∈ u \ v, ∀ j ∈ v \ u, w i ≤ w j) :
    ∑ i ∈ u, w i ≤ ∑ i ∈ v, w i := by
  have size : (u \ v).card ≤ (v \ u).card := by
    have h := card_sdiff_add_card_inter u v
    have h' := card_sdiff_add_card_inter v u
    rw [inter_comm] at h'
    omega
  have extras : ∑ i ∈ u \ v, w i ≤ ∑ i ∈ v \ u, w i := by
    rcases (u \ v).eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨a,ha,ma⟩ := exists_max_image _ w h
    calc
      _ ≤ ∑ _i ∈ u \ v, w a := sum_le_sum ma
      _ ≤ ∑ _j ∈ v \ u, w a := by
        simp only [sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ size
      _ ≤ _ := sum_le_sum (fun j hj => top a ha _ hj)
  have a := sum_inter_add_sum_sdiff u v w
  have b := sum_inter_add_sum_sdiff v u w
  rw [inter_comm] at b
  omega

end IsomerDelay
