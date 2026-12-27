module

public import SeparableParts.Rank

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


/-- Positive degree data with sum 2m, specified maximum D, and D ≤ m. -/
structure Degrees (s : Multiset ℕ) (m D : ℕ) : Prop where
  order : 2 ≤ s.card
  positive : Positive s
  total : s.sum = 2*m
  top : D ∈ s
  dominates : ∀ z ∈ s, z ≤ D
  bound : D ≤ m

def leastCount (s : Multiset ℕ) (m D : ℕ) : ℕ :=
  max (s.card + D - (m+1)) (LeafBound s)

def leastConnected (s : Multiset ℕ) (m D : ℕ) : ℕ :=
  if m+1 = s.card then s.card-1 else max (s.card + D - (m+1)) (s.count 1 + 1)

variable {s t : Multiset ℕ} {b c x y m D k : ℕ}

theorem Degrees.gcd_pos (d : Degrees s m D) : 0 < s.gcd := by
  by_contra! h
  have hd := Multiset.gcd_dvd d.top
  rw [show s.gcd = 0 by omega,zero_dvd_iff] at hd
  exact (d.positive _ d.top).ne' hd

theorem Degrees.even (d : Degrees s m D) : 2 ∣ s.sum := ⟨m,d.total⟩

theorem Degrees.split (d : Degrees s m D) :
    ∃ u, s = replicate (s.count 1) 1 + u ∧ ∀ z ∈ u, 2 ≤ z := by
  have he := filter_add_not (Eq 1) s
  rw [filter_eq] at he
  refine ⟨_,he.symm,fun z hz => ?_⟩
  rcases mem_filter.mp hz with ⟨hm,hne⟩
  have ht := d.positive z hm
  omega

theorem Parts.minimum (h : Parts b c s) (d : Degrees s m D) :
    leastCount s m D ≤ b := by
  have hh := h.hub D d.top
  have hf := h.leaf_bound
  have := d.total
  unfold leastCount
  omega

theorem Parts.minimum_connected (h : Parts b 1 s) (d : Degrees s m D)
    (hm : s.card ≤ m) : leastConnected s m D ≤ b := by
  have hh := h.hub D d.top
  have := d.total
  have hf := (h.connected_leaves rfl).2.2 (by omega)
  unfold leastConnected
  split <;> omega

theorem take_entries (h : k ≤ s.card) : ∃ u v, s = u+v ∧ u.card = k := by
  induction k generalizing s with
  | zero => exact ⟨0,s,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨x,s,rfl⟩ := exists_head (s:=s) (by omega)
    rw [card_cons] at h
    obtain ⟨u,v,rfl,hk⟩ := ih (s:=s) (by omega)
    exact ⟨x ::ₘ u,v,by rw [cons_add],by rw [card_cons,hk]⟩

theorem Parts.add_pairs (h : Parts b c s) (q : ℕ) :
    Parts (b+q) (c+q) (replicate (2*q) 1 + s) := by
  induction q with
  | zero => simpa
  | succ q ih =>
    have ht := Parts.isolated (bundle (x:=1) (by decide)) ih
    rw [show 2*(q+1) = 2*q+1+1 by omega, replicate_succ,replicate_succ,
      cons_add,cons_add,← Nat.add_assoc,← Nat.add_assoc]
    rwa [cons_add,cons_add,zero_add] at ht

theorem Parts.star (h : Parts b c (x ::ₘ s)) (hp : Positive t) :
    Parts (b+t.card) c ((x+t.sum) ::ₘ (s+t)) := by
  induction t using Multiset.induction_on generalizing x b with
  | empty => simpa
  | cons y t ih =>
    obtain ⟨hy,hp⟩ := positive_cons.mp hp
    have ht := Parts.leaf hy (ih h hp)
    rw [card_cons,sum_cons,add_cons,← Nat.add_assoc,
      show x+(y+t.sum) = y+(x+t.sum) by omega,cons_swap (y+(x+t.sum)) y]
    exact ht

end SeparableParts
