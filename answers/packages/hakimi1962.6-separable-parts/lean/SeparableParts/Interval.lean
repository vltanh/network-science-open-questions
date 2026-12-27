module

public import SeparableParts.Fill

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y D m b : ℕ}

theorem low_count {s : Multiset ℕ} {m D b : ℕ} (d : Degrees s m D) (h : Low s m D b) :
    Attains s b := by
  obtain ⟨x,D',rfl,hD,ho⟩ := ordered_degrees d
  by_cases he : x=D
  · apply constant_low d _ h
    intro z hz
    simp only [mem_cons] at hz
    rcases hz with hz | hz | hz
    · omega
    · exact hz
    have := ho z hz
    omega
  obtain ⟨hl,hn,hm,hd⟩ := h
  rcases hl.eq_or_lt with hl | hl
  · rw [← hl]
    exact minimum_count d
  have hb : 2 ≤ b := by
    have := d.order
    unfold leastCount LeafBound at hl
    split at hl <;> omega
  have hx := d.positive _ (mem_cons_self ..)
  by_cases h1 : x=1
  · subst x
    have hp := d.positive
    simp only [positive_cons] at hp
    obtain ⟨y,u,heq,hy,h'⟩ :=
      spare_leaf (D:=D) (by omega) (by simp only [card_cons] at hn;omega) hp.2.2
    rw [heq] at d hl hn ⊢
    obtain ⟨z,d',h⟩ := leaf_step d hy h' hl hn hm
    obtain ⟨c,hc⟩ := low_count d' h
    have hh := Parts.leaf (x:=1) (by decide) hc
    rw [Nat.add_sub_of_le hy.le,Nat.sub_add_cancel (by omega : 1 ≤ b)] at hh
    exact ⟨c,hh⟩
  rcases large_step d (by omega) (by omega) ho hb hl hn hd with h' | ⟨z,d',h⟩
  · exact h'
  obtain ⟨c,hc⟩ := low_count d' h
  have hh := Parts.leaf hx hc
  rw [Nat.add_sub_of_le hD,Nat.sub_add_cancel (by omega : 1 ≤ b)] at hh
  exact ⟨c,hh⟩
termination_by b
decreasing_by all_goals omega

theorem counts_interval (d : Degrees s m D) (b : ℕ) :
    Attains s b ↔ leastCount s m D ≤ b ∧ b ≤ mostCount s m := by
  have hlo := least_count d
  have hhi := most_count d
  constructor
  · intro h
    exact ⟨hlo.2 h,hhi.2 h⟩
  rintro ⟨hl,hh⟩
  rcases hh.eq_or_lt with rfl | hh
  · exact hhi.1
  obtain ⟨c,hc⟩ := hhi.1
  have hn := d.order
  by_cases h : b+3 ≤ s.card
  · apply low_count d
    have := d.total
    refine ⟨hl,h,?_,?_⟩
    · have := hc.size.1
      omega
    intro he
    have := (hc.parity he).1
    omega
  have hp : 0 < c := by
    obtain ⟨x,t,rfl⟩ := exists_head (s:=s) (by omega)
    exact hc.nonempty
  have := hc.rank
  have ht := hc.tree (by omega) (by omega)
  have hs := ht.scaled_bound
  rw [show b = s.card-2 by omega]
  apply (near_rank_iff d).mpr
  unfold leastCount at hl
  omega

end SeparableParts
