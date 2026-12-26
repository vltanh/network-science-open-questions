module

public import CriticalExit.Average

@[expose] public section

open Finset
open scoped Classical
namespace CriticalExit

variable {I : Type*} {s u : Finset I} {p q : ℝ}

lemma ignore (p : ℝ) (u d : Finset I) (hd : Disjoint d u) (f : Finset I → ℝ) :
    avg p (d ∪ u) (fun o => f (o ∩ u)) = avg p u f := by
  induction d using Finset.induction_on with
  | empty =>
    rw [empty_union]
    exact avg_congr fun o ho => by rw [inter_eq_left.mpr ho]
  | @insert i d hi ih =>
    obtain ⟨h,hdu⟩ := disjoint_insert_left.mp hd
    have hi' : i ∉ d ∪ u := by simp [hi,h]
    have he (o : Finset I) : insert i o ∩ u = o ∩ u := by
      ext j
      by_cases hij : j = i <;> simp [hij,h]
    rw [insert_union, avg_insert hi']
    simp_rw [he, ih hdu]
    ring

theorem avg_restrict (p : ℝ) (hu : u ⊆ s) (f : Finset I → ℝ) :
    avg p s (fun o => f (o ∩ u)) = avg p u f := by
  simpa only [sdiff_union_of_subset hu] using ignore p u (s \ u) (disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)) f

theorem thin (s : Finset I) (p q : ℝ) (f : Finset I → ℝ) :
    avg p s (fun a => avg q s (fun b => f (a ∩ b))) = avg (p*q) s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [avg,mass]
  | @insert i s hi ih =>
    have low : avg p s (fun a => avg q (insert i s) (fun b => f (a ∩ b))) =
        avg (p*q) s f := by
      rw [← ih f]
      refine avg_congr fun a ha => ?_
      have hi' := notMem_mono ha hi
      have he (b : Finset I) : a ∩ insert i b = a ∩ b := by
        ext j
        by_cases h : j = i <;> simp [h,hi']
      rw [avg_insert hi]
      simp_rw [he]
      ring
    have high : avg p s (fun a => avg q (insert i s) (fun b => f (insert i a ∩ b))) =
        (1-q)*avg (p*q) s f + q*avg (p*q) s (fun o => f (insert i o)) := by
      rw [← ih f, ← ih (fun o => f (insert i o)), ← avg_mul, ← avg_mul, ← avg_add]
      refine avg_congr fun a _ => ?_
      rw [avg_insert hi]
      congr 2
      · refine avg_congr fun b hb => ?_
        have hi' := notMem_mono hb hi
        have he : insert i a ∩ b = a ∩ b := by
          ext j
          by_cases h : j = i <;> simp [h,hi']
        rw [he]
      · refine avg_congr fun b _ => ?_
        have he : insert i a ∩ insert i b = insert i (a ∩ b) := by
          ext j
          by_cases h : j = i <;> simp [h]
        rw [he]
    rw [avg_insert hi, low, high, avg_insert hi]
    ring

lemma all_present (p : ℝ) (u : Finset I) :
    prob p u (fun o => u ⊆ o) = p ^ #u := by
  induction u using Finset.induction_on with
  | empty => simp [prob,mass]
  | @insert i u hi ih =>
    have l : prob p u (fun o => insert i u ⊆ o) = 0 := by
      exact (prob_congr (B := fun _ => False) fun o ho => iff_false_intro
        fun h => hi (ho (h (mem_insert_self _ _)))).trans (prob_empty _ _)
    have h : prob p u (fun o => insert i u ⊆ insert i o) = prob p u (fun o => u ⊆ o) := by
      refine prob_congr fun o _ => ⟨?_, insert_subset_insert i⟩
      intro hs j hj
      exact (mem_insert.mp (hs (mem_insert_of_mem hj))).resolve_left (ne_of_mem_of_not_mem hj hi)
    rw [prob_insert hi, l, h, ih, card_insert_of_notMem hi, pow_succ]
    ring

theorem retain (p : ℝ) (h : u ⊆ s) :
    prob p s (fun o => u ⊆ o) = p ^ #u := by
  rw [← all_present, ← avg_prob p u, ← avg_restrict p h, avg_prob]
  refine prob_congr fun o _ => ?_
  simp

end CriticalExit
