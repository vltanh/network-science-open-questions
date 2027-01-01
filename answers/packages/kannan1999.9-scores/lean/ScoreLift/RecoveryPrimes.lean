module

public import ScoreLift.RecoveryMargins

@[expose] public section

namespace ScoreLift.Recovery

open Finset
open scoped BigOperators Classical

noncomputable section

variable {m n p : ℕ} {r c : List ℕ}

lemma chosen_eq (hr : 0 < r.length) (hc : 0 < c.length) (hb : balanced r c = true) :
    chosen r c = primeList r.length c.length := by
  have hr' := List.isEmpty_eq_false_iff.mpr (List.length_pos_iff.mp hr)
  have hc' := List.isEmpty_eq_false_iff.mpr (List.length_pos_iff.mp hc)
  simp [chosen,hb,hr',hc']

lemma chosen_nodup (r c : List ℕ) : (chosen r c).Nodup := by
  unfold chosen
  split
  · exact List.nodup_range.filter _
  exact List.nodup_nil

lemma mem_primeList : p ∈ primeList m n ↔ p.Prime ∧ m+n+2 < p ∧ p ≤ primeLimit m n := by
  simp only [primeList,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2.2,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1⟩⟩

lemma chosen_input (hp : p ∈ chosen r c) :
    0 < r.length ∧ 0 < c.length ∧ balanced r c = true := by
  unfold chosen at hp
  split at hp
  · rename_i h
    simp only [Bool.and_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,List.isEmpty_eq_false_iff] at h
    exact ⟨List.length_pos_iff.mpr h.1.2,List.length_pos_iff.mpr h.2,h.1.1⟩
  simp at hp

lemma chosen_info (hp : p ∈ chosen r c) :
    p.Prime ∧ r.length+c.length+2 < p ∧ p ≤ primeLimit r.length c.length := by
  obtain ⟨hr,hc,hb⟩ := chosen_input hp
  rw [chosen_eq hr hc hb] at hp
  exact mem_primeList.mp hp

lemma chosen_length (hr : 0 < r.length) (hc : 0 < c.length) (hb : balanced r c = true) :
    r.length*c.length < (chosen r c).length := by
  have h : (chosen r c).toFinset =
      (Ioc (r.length+c.length+2) (primeLimit r.length c.length)).filter Nat.Prime := by
    ext p
    simp only [chosen_eq hr hc hb,List.mem_toFinset,mem_primeList,mem_filter,mem_Ioc]
    exact ⟨fun h => ⟨h.2,h.1⟩,fun h => ⟨h.2,h.1⟩⟩
  rw [← List.toFinset_card_of_nodup (chosen_nodup r c),h]
  exact supply _ _

lemma list_prod {P : List ℕ} (h : P.Nodup) : P.prod = ∏ p ∈ P.toFinset, p := by
  simpa using (List.prod_toFinset id h).symm

lemma chosen_prod (hr : 0 < r.length) (hc : 0 < c.length) (hb : balanced r c = true) :
    2^(r.length*c.length) < (chosen r c).prod := by
  have h := chosen_nodup r c
  calc
    _ < 2^(chosen r c).length := Nat.pow_lt_pow_right (by decide) (chosen_length hr hc hb)
    _ = ∏ _p ∈ (chosen r c).toFinset, (2 : ℕ) := by
      rw [prod_const,List.toFinset_card_of_nodup h]
    _ ≤ ∏ p ∈ (chosen r c).toFinset, p :=
      prod_le_prod (fun p hp => (chosen_info (List.mem_toFinset.mp hp)).1.two_le)
    _ = _ := (list_prod h).symm

end

end ScoreLift.Recovery
