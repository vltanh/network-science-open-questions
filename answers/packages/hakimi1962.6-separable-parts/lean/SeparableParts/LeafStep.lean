module

public import SeparableParts.TwoBlocks

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


def Ready (s : Multiset ℕ) (b : ℕ) : Prop :=
  Parts b 1 s ∨ ∃ x y t, s = x ::ₘ y ::ₘ t ∧
    0 < x ∧ x < y ∧ Eligible ((y-x) ::ₘ t) (b-1)

variable {s t : Multiset ℕ} {x y D b : ℕ}

theorem ready_peel (hx : 0 < x) (hy : x < y)
    (h : Eligible ((y-x) ::ₘ s) (b-1)) :
    Ready (x ::ₘ y ::ₘ s) b := .inr ⟨x,y,s,rfl,hx,hy,h⟩

theorem Window.leaf_two (h : Window s b) (h1 : 1 ∈ s) (h2 : 2 ∈ s) :
    Eligible s b := by
  apply h.leaf h1
  intro _ he
  have := he 2 h2
  omega

theorem all_threes (h : ∀ z ∈ s, z = 3) (k : ℕ) (hn : k ≤ s.card) : k ≤ high s := by
  rw [high_eq (fun z hz => by rw [h z hz])]
  exact hn

theorem leaf_at_two (h : Eligible (1 ::ₘ 2 ::ₘ s) b) (hi : Interior (1 ::ₘ 2 ::ₘ s) b)
    (hb : 3 ≤ b) : Ready (1 ::ₘ 2 ::ₘ s) b := by
  have hw := peel_one h.toWindow hi hb (by decide)
  change Window (1 ::ₘ s) (b-1) at hw
  by_cases he : b=4 ∧ ∀ z ∈ s, z=3
  · rcases he with ⟨rfl,he⟩
    have hn := h.rank
    simp only [card_cons] at hn
    obtain ⟨z,t,rfl⟩ := exists_head (s:=s) (by omega)
    have hz := he z (mem_cons_self ..)
    subst z
    rw [cons_swap 2] at h hi ⊢
    have ht := peel_one h.toWindow hi hb (by decide)
    change Window (2 ::ₘ 2 ::ₘ t) 3 at ht
    rw [card_cons] at hn
    have hm := all_threes (s:=t) (fun z hz => he z (mem_cons_of_mem hz)) 3 (by omega)
    obtain ⟨w,hw⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < t.card by omega))
    have h3 : 3 ∈ t := by rwa [← he w (mem_cons_of_mem hw)]
    exact ready_peel (by decide) (by decide) (ht.twos_threes
      (by rw [high_cons,high_cons];omega) (by simp) (by simp [h3]) (by decide))
  apply ready_peel (by decide) (by decide)
  apply hw.leaf (mem_cons_self ..)
  intro hb' hh hc
  rw [count_cons_self] at hc
  have h1 := count_eq_zero.mp (show s.count 1 = 0 by omega)
  apply he
  refine ⟨by omega,?_⟩
  intro z hz
  exact (hh z (mem_cons_of_mem hz)).resolve_left (fun heq => h1 (heq ▸ hz))

theorem leaf_kept (h : Eligible (1 ::ₘ D ::ₘ t) b) (hi : Interior (1 ::ₘ D ::ₘ t) b)
    (hb : 3 ≤ b) (hD : 3 ≤ D) (hl : 1 ∈ t) :
    Ready (1 ::ₘ D ::ₘ t) b := by
  have hw := peel_one h.toWindow hi hb (by omega)
  by_cases h3 : 3 ∈ t
  · obtain ⟨s,rfl⟩ := exists_cons_of_mem h3
    rw [cons_swap D] at h hi ⊢
    have ht := peel_one h.toWindow hi hb (by decide)
    have hl' := (mem_cons.mp hl).resolve_left (by decide)
    exact ready_peel (by decide) (by decide)
      (ht.leaf_two (by simp [hl']) (by simp))
  apply ready_peel (by decide) (by omega)
  apply hw.leaf (mem_cons_of_mem hl)
  intro _ he
  have ht : ∀ z ∈ t, z=1 := by
    intro z hz
    exact (he z (mem_cons_of_mem hz)).resolve_right (fun hh => h3 (hh ▸ hz))
  have hc := congrArg (count 1) (eq_replicate_of_mem ht)
  rw [count_replicate_self] at hc
  have hn := h.rank
  simp only [card_cons] at hn
  rw [count_cons]
  omega

theorem leaf_alone (h : Eligible (1 ::ₘ D ::ₘ t) b) (hi : Interior (1 ::ₘ D ::ₘ t) b)
    (hb : 3 ≤ b) (hD : 3 ≤ D) (ho : ∀ z ∈ t, 3 ≤ z ∧ z ≤ D) :
    Ready (1 ::ₘ D ::ₘ t) b := by
  have hw := peel_one h.toWindow hi hb (by omega)
  have hn := h.rank
  simp only [card_cons] at hn
  have hh : 3 ≤ high ((D-1) ::ₘ t) := by
    rw [high_cons,high_eq (fun z hz => (ho z hz).1)]
    omega
  by_cases hm : ∃ z ∈ (D-1) ::ₘ t, 4 ≤ z
  · exact ready_peel (by decide) (by omega) (hw.large hh hm
      (parity_many hw (fun z hz => (ho z hz).1)))
  push Not at hm
  have ht : ∀ z ∈ t, z = 3 := fun z hz =>
    by have := (ho z hz).1;have := hm z (mem_cons_of_mem hz);omega
  obtain ⟨z,s,rfl⟩ := exists_head (s:=t) (by omega)
  have hz := ht z (mem_cons_self ..)
  subst z
  have hu := hm _ (mem_cons_self ..)
  have ht' : ∀ z ∈ s, z = 3 := fun z hz => ht z (mem_cons_of_mem hz)
  rw [card_cons] at hn
  rcases (show D=3 ∨ D=4 by omega) with rfl | rfl
  · have hb' : b ≠ 3 := by
      intro he
      apply h.three he
      · simp; exact fun z hz => .inr (ht' z hz)
      rw [count_cons_self,count_cons_of_ne (by decide),count_cons_of_ne (by decide),
        leaves_absent (fun z hz => by rw [ht' z hz];decide)]
    exact ready_peel (by decide) (by decide)
      (hw.twos_threes hh (by simp) (by simp) (by omega))
  rw [cons_swap 4] at h hi ⊢
  have hx := peel_one h.toWindow hi hb (by decide)
  change Window (2 ::ₘ 4 ::ₘ s) (b-1) at hx
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < s.card by omega))
  have h3 : 3 ∈ s := by rwa [← ht' z hz]
  have hh' := all_threes ht' 3 (by omega)
  exact ready_peel (by decide) (by decide) (hx.large
    (by rw [high_cons,high_cons];omega) ⟨4,by simp,by decide⟩
    (mixed (z:=3) (by simp [h3]) (by decide)))

theorem leaf_ready (h : Eligible (1 ::ₘ D ::ₘ t) b) (hi : Interior (1 ::ₘ D ::ₘ t) b)
    (hb : 3 ≤ b) (ho : ∀ z ∈ t, 1 ≤ z ∧ z ≤ D) :
    Ready (1 ::ₘ D ::ₘ t) b := by
  have ht := h.size
  have hn := h.rank
  simp only [sum_cons,card_cons] at ht hn
  have hD : 2 ≤ D := by
    by_contra! hw
    have hl := sum_le_card_nsmul t 1 (fun z hz => (ho z hz).2.trans (by omega))
    simp at hl
    omega
  by_cases he : D = 2
  · subst D
    exact leaf_at_two h hi hb
  by_cases h2 : 2 ∈ t
  · obtain ⟨u,rfl⟩ := exists_cons_of_mem h2
    rw [cons_swap D] at h hi ⊢
    exact leaf_at_two h hi hb
  by_cases h1 : 1 ∈ t
  · exact leaf_kept h hi hb (by omega) h1
  apply leaf_alone h hi hb (by omega)
  intro z hz
  have := ho z hz
  have : z ≠ 1 := fun e => h1 (e ▸ hz)
  have : z ≠ 2 := fun e => h2 (e ▸ hz)
  omega

end SeparableParts
