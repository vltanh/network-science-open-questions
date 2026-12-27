module

public import SeparableParts.Obstructions

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


def Twos (s : Multiset ℕ) : Prop := ∀ z ∈ s, z = 2

/-- Local degrees x,y at marked vertices. Either the contacts share a
nontrivial block or a nonempty bridge path joins them. -/
def Profile (x y b : ℕ) : Prop :=
  (∃ p i j, 2 ≤ p ∧ x = p+2*i ∧ y = p+2*j ∧ b = i+j+1) ∨
  (∃ i j, x = 1+2*i ∧ y = 1+2*j ∧ i+j+1 ≤ b)

variable {s t u v : Multiset ℕ} {x y a b c z : ℕ}

theorem Twos.sum (h : Twos s) : s.sum = s.card*2 := by
  simpa using congrArg Multiset.sum (eq_replicate_of_mem h)

theorem Twos.left (h : Twos (s+t)) : Twos s :=
  fun z hz => h z (mem_add.mpr (.inl hz))

theorem Twos.right (h : Twos (s+t)) : Twos t :=
  fun z hz => h z (mem_add.mpr (.inr hz))

theorem Twos.tail (h : Twos (a ::ₘ s)) : Twos s :=
  fun z hz => h z (mem_cons_of_mem hz)

theorem Profile.symm (h : Profile x y b) : Profile y x b := by
  rcases h with ⟨p,i,j,hp,hx,hy,hb⟩ | ⟨i,j,hx,hy,hb⟩
  · exact .inl ⟨p,j,i,hp,hy,hx,by omega⟩
  exact .inr ⟨j,i,hy,hx,by omega⟩

theorem Profile.step (h : Profile x y b) : Profile (2+x) y (b+1) := by
  rcases h with ⟨p,i,j,hp,hx,hy,hb⟩ | ⟨i,j,hx,hy,hb⟩
  · exact .inl ⟨p,i+1,j,hp,by omega,hy,by omega⟩
  exact .inr ⟨i+1,j,by omega,hy,by omega⟩

theorem Profile.single (h : Profile x 2 b) : x = 2*b := by
  rcases h with ⟨p,i,j,hp,hx,hy,hb⟩ | ⟨i,j,hx,hy,hb⟩ <;> omega

theorem Profile.path (h : Profile 1 y b) : Profile 1 y (b+1) := by
  rcases h with ⟨p,i,j,hp,hx,hy,hb⟩ | ⟨i,j,hx,hy,hb⟩
  · omega
  exact .inr ⟨i,j,hx,hy,by omega⟩

theorem Profile.start (hx : 0 < x) : Profile x x 1 := by
  by_cases h : 2 ≤ x
  · exact .inl ⟨x,0,0,h,by omega,by omega,rfl⟩
  exact .inr ⟨0,0,by omega,by omega,by omega⟩

theorem Profile.join (hx : 0 < x) : Profile (x+2*b) x (b+1) := by
  by_cases h : 2 ≤ x
  · exact .inl ⟨x,b,0,h,rfl,by omega,rfl⟩
  exact .inr ⟨b,0,by omega,by omega,by omega⟩

theorem Block.two_marked (h : Block (x ::ₘ y ::ₘ s)) (ht : Twos s) : x = y := by
  have hx := h.maximum x (by simp)
  have hy := h.maximum y (by simp)
  simp only [sum_cons,card_cons] at hx hy
  have := ht.sum
  omega

theorem Block.one_marked (h : Block (x ::ₘ s)) (ht : Twos s) : x = 2 := by
  obtain ⟨y,u,rfl⟩ := exists_head h.end.2
  exact (h.two_marked ht.tail).trans (ht y (mem_cons_self ..))

def Marked (b : ℕ) : Prop :=
  ∀ {x y : ℕ} {s : Multiset ℕ}, Parts b 1 (x ::ₘ y ::ₘ s) → Twos s → Profile x y b

theorem profile_at_cut (ih : Marked b) (hl : Block (a ::ₘ u))
    (hr : Parts b 1 (z ::ₘ v)) (he : u+v = y ::ₘ s) (ht : Twos s) :
    Profile (a+z) y (b+1) := by
  have hm : y ∈ u+v := by rw [he];simp
  rcases mem_add.mp hm with hm | hm
  · obtain ⟨t,rfl⟩ := exists_cons_of_mem hm
    rw [cons_add] at he
    rw [← (cons_inj_right _).mp he] at ht
    have ha := hl.two_marked ht.left
    have he := hr.order (by decide)
    rw [card_cons] at he
    obtain ⟨w,v,rfl⟩ := exists_head (s:=v) (by omega)
    have hw := ht.right w (mem_cons_self ..)
    subst w
    have hz := (ih hr ht.right.tail).single
    rw [hz,← ha]
    exact Profile.join hl.end.1
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hm
  rw [add_cons] at he
  rw [← (cons_inj_right _).mp he] at ht
  rw [hl.one_marked ht.left]
  exact (ih hr ht.right).step

theorem profile_leaf (ih : Marked b) (hr : Parts b 1 (1 ::ₘ v))
    (he : 1 ::ₘ y ::ₘ s = 2 ::ₘ 1 ::ₘ v) (ht : Twos s) :
    Profile 1 y (b+1) := by
  rw [cons_swap 2] at he
  have he' := (cons_inj_right _).mp he
  rcases cons_eq_cons.mp he' with ⟨rfl,rfl⟩ | ⟨_,w,h1,h2⟩
  · have := ht.sum
    have hh := hr.even
    rw [sum_cons] at hh
    omega
  rw [h1] at ht
  rw [h2] at hr
  exact (ih hr ht.tail).path

theorem profile (b : ℕ) : Marked b := by
  induction b with
  | zero =>
    intro x y s h _
    cases h
  | succ b ih =>
    intro x y s h ht
    by_cases hb : b = 0
    · subst b
      have he := h.one.two_marked ht
      rw [← he]
      exact Profile.start h.one.end.1
    obtain ⟨a,z,u,v,he,hl,hr⟩ := h.split_connected (by omega)
    have hm : a+z ∈ x ::ₘ y ::ₘ s := by rw [he]; simp
    rcases mem_cons.mp hm with hx | hm
    · subst x
      exact profile_at_cut ih hl hr ((cons_inj_right _).mp he.symm) ht
    rcases mem_cons.mp hm with hy | hm
    · subst y
      rw [cons_swap x] at he
      exact (profile_at_cut ih hl hr ((cons_inj_right _).mp he.symm) ht).symm
    have h2 := ht _ hm
    have ha := hl.end.1
    have hz := hr.positive _ (mem_cons_self ..)
    have hu := hl.leaves.resolve_right (by omega)
    obtain ⟨rfl,rfl⟩ := hu
    have hz' : z = 1 := by omega
    subst z
    rw [cons_add,zero_add] at he
    have hone : 1 ∈ x ::ₘ y ::ₘ s := by rw [he];simp
    simp only [mem_cons] at hone
    rcases hone with rfl | rfl | h'
    · exact profile_leaf ih hr he ht
    · rw [cons_swap x] at he
      exact (profile_leaf ih hr he ht).symm
    have := ht 1 h'
    omega

end SeparableParts
