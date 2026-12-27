module

public import SeparableParts.LargeStep

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {D b : ℕ}

theorem two_max_three (h : Eligible (2 ::ₘ 3 ::ₘ t) b) (hi : Interior (2 ::ₘ 3 ::ₘ t) b)
    (hb : 3 ≤ b) (ho : ∀ z ∈ t, 2 ≤ z ∧ z ≤ 3) :
    Ready (2 ::ₘ 3 ::ₘ t) b := by
  have hw := peel_largest h.toWindow hi hb (by decide) (by decide) ho
  by_cases hc : b=4 ∧ ∀ z ∈ t, z=3
  · rcases hc with ⟨rfl,ht⟩
    left
    have he := h.even
    have hn := h.rank
    rw [card_cons,card_cons] at hn
    have hz : 3 ::ₘ t = replicate (t.card+1) 3 := by
      rw [replicate_succ,← eq_replicate_of_mem ht]
    rw [hz] at he ⊢
    simp at he
    exact side_two (by omega) (by omega)
  apply ready_peel (by decide) (by decide)
  apply hw.leaf (by simp)
  intro hh hm _
  apply hc
  refine ⟨by omega,fun z hz => ?_⟩
  have := ho z hz
  have := hm z (mem_cons_of_mem hz)
  omega

theorem two_with_three (h : Eligible (2 ::ₘ D ::ₘ t) b) (hi : Interior (2 ::ₘ D ::ₘ t) b)
    (hb : 3 ≤ b) (hD : 4 ≤ D) (ho : ∀ z ∈ t, 2 ≤ z ∧ z ≤ D) (hh : 2 ≤ high t)
    (h3 : 3 ∈ t) : Ready (2 ::ₘ D ::ₘ t) b := by
  by_cases hs : 2*D+2*(t.card+2)+2 ≤ (2 ::ₘ D ::ₘ t).sum+2*b
  · obtain ⟨s,rfl⟩ := exists_cons_of_mem h3
    rw [cons_swap D] at h hi hs ⊢
    have hw : Window ((3-2) ::ₘ D ::ₘ s) (b-1) := by
      apply window_peel h.toWindow hi hb (by decide)
      · intro z hz
        rcases mem_cons.mp hz with rfl | hz
        · omega
        exact (ho z (mem_cons_of_mem hz)).1
      intro z hz
      rw [card_cons] at hs ⊢
      rcases mem_cons.mp hz with rfl | hz
      · omega
      have := (ho z (mem_cons_of_mem hz)).2
      omega
    apply ready_peel (by decide) (by decide)
    apply hw.leaf (by simp)
    intro _ hm
    have := hm D (by simp)
    omega
  have he := h.even
  have ht := high_sum (fun z hz => (ho z hz).1)
  simp only [sum_cons] at hs he
  have hd : 6 ≤ D := by omega
  have hw := peel_largest h.toWindow hi hb (by decide) (by omega) ho
  exact ready_peel (by decide) (by omega) (hw.large
    (by rw [high_cons];split <;> omega) ⟨D-2,mem_cons_self ..,by omega⟩
      (mixed (mem_cons_of_mem h3) (by decide)))

theorem count_fours (ho : ∀ z ∈ t, 2 ≤ z ∧ z ≤ 4)
    (h3 : 3 ∉ t) (hh : high t = 2) :
    ∃ s, t = 4 ::ₘ 4 ::ₘ s ∧ Twos s := by
  obtain ⟨x,hx,hx'⟩ := high_pos (s:=t) (by omega)
  have he : x=4 := by
    have := ho x hx
    have : x ≠ 3 := fun he => h3 (he ▸ hx)
    omega
  subst x
  obtain ⟨s,rfl⟩ := exists_cons_of_mem hx
  rw [high_cons,ite_eq_left (by decide : 3 ≤ 4)] at hh
  obtain ⟨y,hy,hy'⟩ := high_pos (s:=s) (by omega)
  have he : y=4 := by
    have := ho y (mem_cons_of_mem hy)
    have : y ≠ 3 := fun he => h3 (mem_cons_of_mem (he ▸ hy))
    omega
  subst y
  obtain ⟨u,rfl⟩ := exists_cons_of_mem hy
  rw [high_cons,ite_eq_left (by decide : 3 ≤ 4)] at hh
  refine ⟨_,rfl,fun z hz => ?_⟩
  have := (ho z (by simp [hz])).1
  obtain ⟨v,rfl⟩ := exists_cons_of_mem hz
  rw [high_cons] at hh
  split at hh <;> omega

theorem three_fours (h : Eligible (2 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ s) b)
    (hb : 3 ≤ b) (ht : Twos s) : Parts b 1 (2 ::ₘ 4 ::ₘ 4 ::ₘ 4 ::ₘ s) := by
  have hd : Divides 2 s := fun z hz => by rw [ht z hz]
  have hp := h.parity (by simp [hd])
  have hn := h.rank
  simp only [card_cons,sum_cons] at hn hp
  have := ht.sum
  have hb4 : b = 4 := by omega
  have hu := profile_parts (x:=4) (y:=4) (k:=s.card+1) (b:=3)
    (by decide) (by decide) (.inl ⟨2,1,1,by decide,rfl,rfl,rfl⟩) (by omega)
  rw [replicate_succ,← eq_replicate_of_mem ht,cons_swap 4 2,cons_swap 4 2] at hu
  rw [hb4]
  exact Parts.leaf (x:=2) (by decide) hu

theorem two_ready (h : Eligible (2 ::ₘ D ::ₘ t) b) (hi : Interior (2 ::ₘ D ::ₘ t) b)
    (hb : 3 ≤ b) (ho : ∀ z ∈ t, 2 ≤ z ∧ z ≤ D)
    (hh : 3 ≤ high (2 ::ₘ D ::ₘ t)) : Ready (2 ::ₘ D ::ₘ t) b := by
  rw [high_cons,high_cons] at hh
  have ht : 2 ≤ high t := by split_ifs at hh <;> omega
  obtain ⟨z,hz,hz'⟩ := high_pos (s:=t) (by omega)
  have hD := hz'.trans (ho z hz).2
  by_cases he : D=3
  · subst D
    exact two_max_three h hi hb ho
  by_cases h3 : 3 ∈ t
  · exact two_with_three h hi hb (by omega) ho ht h3
  have hk : 4 ≤ z := by
    have : z ≠ 3 := fun e => h3 (e ▸ hz)
    omega
  by_cases hh' : 3 ≤ high ((D-2) ::ₘ t)
  · have hw := peel_largest h.toWindow hi hb (by decide) (by omega) ho
    exact ready_peel (by decide) (by omega) (hw.large hh'
      ⟨z,mem_cons_of_mem hz,hk⟩ (parity_two h.parity (by omega) (by omega)))
  rw [high_cons] at hh'
  have hd : D=4 := by split at hh' <;> omega
  subst D
  obtain ⟨s,rfl,hs⟩ := count_fours ho h3 (by omega)
  exact .inl (three_fours h hb hs)

end SeparableParts
