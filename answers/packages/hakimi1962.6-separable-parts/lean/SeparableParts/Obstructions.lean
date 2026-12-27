module

public import SeparableParts.Interval

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {x y b c : ℕ}

theorem Parts.one (h : Parts 1 1 s) : Block s := by
  cases h with
  | isolated bl hr =>
    obtain ⟨_,rfl⟩ := hr.zero
    rwa [add_zero]
  | attach _ hr => cases hr

theorem Parts.split_connected (h : Parts (b+1) 1 s) (hb : 0 < b) :
    ∃ x y u v, s = (x+y) ::ₘ (u+v) ∧ Block (x ::ₘ u) ∧ Parts b 1 (y ::ₘ v) := by
  cases h with
  | isolated bl hr => have := hr.zero.1;omega
  | attach bl hr => exact ⟨_,_,_,_,rfl,bl,hr⟩

theorem Block.leaves (h : Block (x ::ₘ s)) :
    (x = 1 ∧ s = 1 ::ₘ 0) ∨ (2 ≤ x ∧ s.count 1 = 0) := by
  rcases h.no_leaves with hh | hh
  · have := h.end.1
    rw [count_cons] at hh
    right
    split at hh <;> omega
  have hx := h.end.1
  have he := congrArg card hh
  simp only [card_cons,card_zero] at he
  have hs := h.pair (by rw [card_cons];omega)
  rw [hs] at hh
  have ht := congrArg sum hh
  simp only [sum_cons,sum_zero] at ht
  have hx' : x=1 := by omega
  exact .inl ⟨hx',by rw [hs,hx']⟩

theorem Parts.two (h : Parts 2 1 s) (hm : ∀ z ∈ s, z ≤ 3) :
    1 ∈ s ∧ ((∀ z ∈ s, z = 1 ∨ z = 3) → s.count 1 = 1) := by
  obtain ⟨x,y,u,v,rfl,hl,hr⟩ := h.split_connected (by decide)
  have hx := hl.end.1
  have hy := hr.one.end.1
  have hw := hm (x+y) (mem_cons_self ..)
  have hu := hl.leaves
  have hv := hr.one.leaves
  constructor
  · rcases hu with ⟨_,rfl⟩ | hu
    · simp
    rcases hv with ⟨_,rfl⟩ | hv
    · simp
    omega
  intro hz
  have := hz (x+y) (mem_cons_self ..)
  rw [count_cons_of_ne (by omega),count_add]
  rcases hu with ⟨_,rfl⟩ | hu <;> rcases hv with ⟨_,rfl⟩ | hv <;>
    (try simp only [count_cons_self,count_zero]) <;> omega

theorem Parts.three (h : Parts 3 1 s) (hm : ∀ z ∈ s, z = 1 ∨ z = 3) :
    s.count 1 ≠ 1 := by
  obtain ⟨x,y,u,v,rfl,hl,hr⟩ := h.split_connected (by decide)
  have hx := hl.end.1
  have hy := hr.positive _ (mem_cons_self ..)
  have hz := hm (x+y) (mem_cons_self ..)
  have hv : ∀ z ∈ v, z = 1 ∨ z = 3 := fun z hz =>
    hm z (mem_cons_of_mem (mem_add.mpr (.inr hz)))
  have ht := hr.two (by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    have := hv z hz
    omega)
  rw [count_cons_of_ne (by omega),count_add]
  rcases hl.leaves with ⟨hx,rfl⟩ | hu
  · have hm' : 1 ∈ v := (mem_cons.mp ht.1).resolve_left (by omega)
    have := count_pos.mpr hm'
    rw [count_cons_self,count_zero]
    omega
  have he : y = 1 := by omega
  have hh := ht.2 (by
    intro z h
    rcases mem_cons.mp h with rfl | h
    · exact .inl he
    exact hv z h)
  rw [he,count_cons_self] at hh
  omega

theorem Parts.four (h : Parts 4 1 s) : ¬∀ z ∈ s, z = 3 := by
  intro hm
  obtain ⟨x,y,u,v,rfl,hl,hr⟩ := h.split_connected (by decide)
  have hy := hr.positive _ (mem_cons_self ..)
  have hz := hm (x+y) (mem_cons_self ..)
  rcases hl.leaves with ⟨_,rfl⟩ | hu
  · have := hm 1 (by simp)
    omega
  have hy' : y = 1 := by omega
  have hv : ∀ z ∈ v, z = 3 := fun z hz =>
    hm z (mem_cons_of_mem (mem_add.mpr (.inr hz)))
  apply hr.three
  · intro z h
    rcases mem_cons.mp h with rfl | h
    · exact .inl hy'
    exact .inr (hv z h)
  rw [hy',count_cons_self,count_eq_zero.mpr (show 1 ∉ v by
    intro hh
    have := hv _ hh
    omega)]

theorem Block.no_even_excess (h : Block s) (hd : Divides 2 s) :
    2*s.card + 2 ≠ s.sum := by
  intro he
  have hm : ∀ z ∈ s, z ≤ 2 := by
    intro z hz
    have := h.maximum z hz
    have := hd z hz
    omega
  have ht := sum_le_card_nsmul s 2 hm
  simp at ht
  omega

theorem Parts.no_even_excess (h : Parts b c s) (hd : Divides 2 s) :
    2*(s.card+b)+2 ≠ s.sum+2*c := by
  induction h with
  | empty => simp
  | @isolated b c u v bl hr ih =>
    have hu : Divides 2 u := fun z hz => hd z (mem_add.mpr (.inl hz))
    have hv : Divides 2 v := fun z hz => hd z (mem_add.mpr (.inr hz))
    have := bl.no_even_excess hu
    have := bl.dense_even hu
    have := bl.even
    have := hr.parity hv
    specialize ih hv
    rw [card_add,sum_add]
    omega
  | @attach b c x y u v bl hr ih =>
    rcases divides_cons.mp hd with ⟨hxy,hdiv⟩
    have hu : Divides 2 u := fun z hz => hdiv z (mem_add.mpr (.inl hz))
    have hx : 2 ∣ x := (Nat.dvd_add_left hu.sum).mp (by simpa only [sum_cons] using bl.even)
    have hdu := divides_cons.mpr ⟨hx,hu⟩
    have hdv : Divides 2 (y ::ₘ v) := divides_cons.mpr ⟨(Nat.dvd_add_right hx).mp hxy,
      fun z hz => hdiv z (mem_add.mpr (.inr hz))⟩
    have ha := bl.no_even_excess hdu
    have hb := bl.dense_even hdu
    have hc := bl.even
    have hp := hr.parity hdv
    specialize ih hdv
    simp only [card_add,card_cons,sum_add,sum_cons] at ha hb hc hp ih ⊢
    omega

end SeparableParts
