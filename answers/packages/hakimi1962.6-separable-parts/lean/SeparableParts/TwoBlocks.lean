module

public import SeparableParts.Window

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {x y D : ℕ}

theorem high_sum (h : ∀ z ∈ s, 2 ≤ z) : 2*s.card + high s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [high]
  | cons y t ih =>
    specialize ih (fun z hz => h z (mem_cons_of_mem hz))
    have := h y (mem_cons_self ..)
    rw [sum_cons,card_cons,high_cons]
    split <;> omega

theorem two_by_peel (h : Window (x ::ₘ D ::ₘ s) 2) (hx : 2 ≤ x)
    (hh : 3 ≤ high (x ::ₘ D ::ₘ s))
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (he : x+2 ≤ D) :
    Parts 2 1 (x ::ₘ D ::ₘ s) := by
  have hn := h.rank
  have heven := peel_even (by omega : x < D) h.even
  simp only [card_cons] at hn
  have hm : ∀ z ∈ (D-x) ::ₘ s, 2 ≤ z := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    exact hx.trans (ho z hz).1
  have hb : Block ((D-x) ::ₘ s) := by
    refine ⟨by rw [card_cons];omega,fun z hz => by have := hm z hz;omega,heven,fun _ => hm,?_⟩
    intro z hz
    rw [sum_cons,card_cons]
    rcases mem_cons.mp hz with rfl | hz
    · have hr := h.roots D (by simp)
      simp only [card_cons,sum_cons] at hr
      omega
    have hz' := (ho z hz).2
    obtain ⟨u,rfl⟩ := exists_cons_of_mem hz
    rw [sum_cons,card_cons]
    rw [card_cons] at hn
    rw [sum_cons,sum_cons] at heven
    have hl : ∀ z ∈ u, x ≤ z := fun z hz => (ho z (mem_cons_of_mem hz)).1
    by_cases hx' : x = 2
    · subst x
      have ht := high_sum hl
      rw [high_cons,high_cons,high_cons] at hh
      split_ifs at hh <;> omega
    have ht := card_mul_le hl
    have : x + 2*u.card ≤ u.card*x + 1 := by nlinarith [show 3 ≤ x by omega]
    omega
  have ht := Parts.leaf (x:=x) (by omega) hb.single
  rwa [Nat.add_sub_of_le (by omega : x ≤ D)] at ht

theorem two_by_split (h : Window (x ::ₘ D ::ₘ s) 2) (hx : 2 ≤ x) (hD : 4 ≤ D)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ D) (he : D ≤ x+1) :
    Parts 2 1 (x ::ₘ D ::ₘ s) := by
  have hn := h.rank
  simp only [card_cons] at hn
  obtain ⟨y,t,rfl⟩ := duplicate (s:=s) (x:=x) (by omega)
    (fun z hz => ⟨(ho z hz).1,(ho z hz).2.trans he⟩)
  have hy := hx.trans (ho y (mem_cons_self ..)).1
  have heven := h.even
  simp only [sum_cons] at heven
  simp only [card_cons] at hn
  have hl : ∀ z ∈ x ::ₘ t, x ≤ z ∧ z ≤ x+1 := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    have := ho z (by simp [hz])
    omega
  have hb := contact_block hx (by rw [card_cons];omega) (y:=D-2)
    (by omega) (by omega) hl (by rw [sum_cons];omega)
  have ht := hb.single.terminal hy
  rw [Nat.add_sub_of_le (by omega : 2 ≤ D)] at ht
  simpa only [cons_swap] using ht

theorem low_two (h : Eligible s 2) (hi : Interior s 2)
    (ht : ¬TwoMarked s) : Parts 2 1 s := by
  have hn := h.rank
  obtain ⟨x,D,t,rfl,hD,ho⟩ := ordered (s:=s) (by omega)
  have hl := hi.1
  have hm : 1 ∉ x ::ₘ D ::ₘ t := fun hz => by have := count_pos.mpr hz;omega
  have hu : ∀ z ∈ x ::ₘ D ::ₘ t, 2 ≤ z := fun z hz =>
    by
      have := h.positive z hz
      have : z ≠ 1 := by rintro rfl;contradiction
      omega
  have hh : 3 ≤ high (x ::ₘ D ::ₘ t) := by
    by_contra! h'
    exact ht (two_marked (by omega) hu (by omega))
  have hx := hu x (mem_cons_self ..)
  have hd : 4 ≤ D := by
    by_contra! hw
    apply hm
    apply h.two rfl
    intro z hz
    simp only [mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · omega
    · omega
    have := ho z hz
    omega
  by_cases hf : x+2 ≤ D
  · exact two_by_peel h.toWindow hx hh ho hf
  exact two_by_split h.toWindow hx hd ho (by omega)

end SeparableParts
