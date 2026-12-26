module

public import CriticalExit.Defs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {I : Type*} {p : ℝ} {i : I} {s : Finset I}

lemma prob_congr {A B : Finset I → Prop} (h : ∀ o ⊆ s, A o ↔ B o) :
    prob p s A = prob p s B := by
  refine sum_congr rfl fun o ho => ?_
  exact if_congr (h o (mem_powerset.mp ho)) rfl rfl

lemma prob_insert (hi : i ∉ s) (A : Finset I → Prop) :
    prob p (insert i s) A = (1-p) * prob p s A + p * prob p s (fun o => A (insert i o)) := by
  unfold prob
  rw [sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun o ho => ?_
    have no := notMem_mono (mem_powerset.mp ho) hi
    simp [mass, prod_insert hi, no, mul_ite]
  · refine sum_congr rfl fun o _ => ?_
    have hm : mass p (insert i s) (insert i o) = p * mass p s o := by
      simp only [mass, prod_insert hi, mem_insert, true_or, ↓reduceIte]
      congr 1
      exact prod_congr rfl fun j hj => by simp [ne_of_mem_of_not_mem hj hi]
    simp [hm, mul_ite]

lemma prob_full (p : ℝ) (s : Finset I) : prob p s (fun _ => True) = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [prob, mass]
  | @insert i s hi ih => rw [prob_insert hi, ih]; ring

lemma prob_nonneg (hp : p ∈ Set.Icc (0 : ℝ) 1) (s : Finset I) (A : Finset I → Prop) :
    0 ≤ prob p s A := by
  refine sum_nonneg fun o _ => ?_
  split
  · refine prod_nonneg fun i _ => ?_
    split
    · exact hp.1
    · exact sub_nonneg.mpr hp.2
  · exact le_rfl

lemma prob_empty (p : ℝ) (s : Finset I) : prob p s (fun _ => False) = 0 := by
  simp [prob]

lemma prob_compl (A : Finset I → Prop) :
    prob p s A + prob p s (fun o => ¬ A o) = 1 := by
  rw [← prob_full p s]
  unfold prob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun o _ => by by_cases h : A o <;> simp [h]

lemma prob_inert (hi : i ∉ s) (A : Finset I → Prop)
    (h : ∀ o, A (insert i o) ↔ A o) : prob p (insert i s) A = prob p s A := by
  rw [prob_insert hi, prob_congr (s := s) (A := fun o => A (insert i o)) (B := A)
    (fun o _ => h o)]
  ring

/-- Closing a prescribed set of irrelevant bonds costs the full product of their
closed probabilities, even at a degenerate parameter. -/
theorem prob_avoid {D : Finset I} (A : Finset I → Prop) (hs : D ⊆ s)
    (hf : ∀ i ∈ D, ∀ o, A (insert i o) ↔ A o) :
    prob p s (fun o => A o ∧ Disjoint o D) = (1-p)^#D * prob p s A := by
  induction D using Finset.induction_on generalizing s with
  | empty => simp
  | @insert i D hi ih =>
    have h := hs (mem_insert_self i D)
    let t := s.erase i
    have nt : i ∉ t := notMem_erase _ _
    have hsub : D ⊆ t := fun j hj => mem_erase.mpr
      ⟨ne_of_mem_of_not_mem hj hi, hs (mem_insert_of_mem hj)⟩
    have eq : insert i t = s := insert_erase h
    rw [← eq, prob_insert nt, prob_inert nt A (hf i (mem_insert_self _ _))]
    have hm : prob p t (fun o => A (insert i o) ∧ Disjoint (insert i o) (insert i D)) = 0 := by
      simp [prob, disjoint_insert_left]
    have hl : prob p t (fun o => A o ∧ Disjoint o (insert i D)) =
        prob p t (fun o => A o ∧ Disjoint o D) := by
      exact prob_congr fun o ho => by simp [disjoint_insert_right, notMem_mono ho nt]
    rw [hm, hl, ih hsub (fun j hj => hf j (mem_insert_of_mem hj)), card_insert_of_notMem hi,
      pow_succ]
    ring

end CriticalExit
