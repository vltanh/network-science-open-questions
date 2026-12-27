module

public import SeparableParts.HubMinimum
public import SeparableParts.Forest

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {b c x y m D f : ℕ}

theorem core_leaves (hn : 2 ≤ s.card) (hl : ∀ z ∈ s, 2 ≤ z)
    (hs : 2*s.card + f ≤ s.sum) (he : 2 ∣ s.sum+f)
    (hh : ∀ z ∈ s, 2*z + 2*s.card ≤ s.sum+f+4) :
    Parts (f+1) 1 (replicate f 1 + s) := by
  induction f generalizing s with
  | zero =>
    simp only [add_zero] at he hh
    rw [replicate_zero,zero_add,zero_add]
    exact Block.single ⟨hn,fun z hz => by have := hl z hz;omega,he,fun _ => hl,hh⟩
  | succ f ih =>
    obtain ⟨x,t,rfl,hx⟩ := take_max (s:=s) (by omega)
    have hx' : 3 ≤ x := by
      by_contra! hw
      have ht := sum_le_card_nsmul (x ::ₘ t) 2 (fun z hz => by
        rcases mem_cons.mp hz with rfl | hz
        · omega
        have := hx z hz
        omega)
      simp only [show ∀ k : ℕ, k • (2:ℕ) = k*2 by simp] at ht
      omega
    have hx2 := hh x (mem_cons_self ..)
    simp only [card_cons,sum_cons] at hn hs he hx2
    have hmin : ∀ z ∈ (x-1) ::ₘ t, 2 ≤ z := by
      intro z hz
      rcases mem_cons.mp hz with rfl | hz
      · omega
      exact hl z (mem_cons_of_mem hz)
    have hmax : ∀ z ∈ (x-1) ::ₘ t, 2*z + 2*((x-1) ::ₘ t).card ≤ ((x-1) ::ₘ t).sum+f+4 := by
      intro z hz
      rw [card_cons,sum_cons]
      rcases mem_cons.mp hz with rfl | hz
      · omega
      have hd := repeat_bound hz (fun z hz => hl z (mem_cons_of_mem hz))
      have := hx z hz
      omega
    have ht := ih (s:=(x-1) ::ₘ t) (by rwa [card_cons]) hmin
      (by rw [card_cons,sum_cons];omega) (by rw [sum_cons];omega) hmax
    rw [add_cons] at ht
    have hg := Parts.leaf (x:=1) (by decide) ht
    rw [show 1+(x-1) = x by omega] at hg
    rwa [replicate_succ, cons_add,add_cons]

theorem minimum_connected (d : Degrees s m D) (hm : s.card ≤ m) :
    Parts (leastConnected s m D) 1 s := by
  have hh : s.count 1+2 ≤ s.card := by
    by_contra! hw
    have ht := (one_center d (by omega)).1.rank
    omega
  unfold leastConnected
  rw [ite_eq_right (by omega)]
  by_cases h : m-D+s.count 1+2 < s.card
  · rw [max_eq_left (by omega)]
    exact hub_minimum d h
  rw [max_eq_right (by have := d.bound;omega)]
  obtain ⟨u,he,hu⟩ := d.split
  have hc := congrArg card he
  have hs := congrArg sum he
  simp only [card_add,card_replicate] at hc
  simp [d.total] at hs
  have ht : Parts (s.count 1+1) 1 (replicate (s.count 1) 1 + u) := by
    apply core_leaves (by omega) hu (by omega) (by omega)
    intro z hz
    have := d.dominates z (by rw [he]; exact mem_add.mpr (.inr hz))
    have := d.bound
    omega
  rwa [← he] at ht

theorem minimum_core (d : Degrees s m D) (hc : s.count 1+2 ≤ s.card)
    (hh : s.card ≤ m-D+s.count 1+2) : Attains s (leastCount s m D) := by
  obtain ⟨u,he,hu⟩ := d.split
  have hn := congrArg card he
  have hs := congrArg sum he
  simp only [card_add,card_replicate] at hn
  simp [d.total] at hs
  have ht : D ∈ u := by
    obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < u.card by omega))
    have hl := (hu z hz).trans (d.dominates z (by rw [he]; exact mem_add.mpr (.inr hz)))
    have ht := d.top
    rw [he] at ht
    exact (mem_add.mp ht).resolve_left (by simp [mem_replicate]; omega)
  have hl := repeat_bound ht hu
  have ha := card_mul_le hu
  have hD := d.bound
  let q := min (s.count 1 / 2) (m-D+2-u.card)
  let f := s.count 1-2*q
  have heq : 2*q+f = s.count 1 := by unfold f q; omega
  have hk : 2*D+2*u.card ≤ u.sum+f+4 := by unfold f q; omega
  have hb : 2*u.card+f ≤ u.sum := by unfold f q; omega
  have hv := core_leaves (s:=u) (f:=f) (by omega) hu hb (by omega)
    (fun z hz => by
      have := d.dominates z (by rw [he]; exact mem_add.mpr (.inr hz))
      omega)
  have hg := hv.add_pairs q
  rw [← add_assoc, ← replicate_add, heq, ← he] at hg
  have he' : f+1+q = leastCount s m D := by
    unfold leastCount LeafBound f q
    rw [ite_eq_left hc]
    omega
  rw [he'] at hg
  exact ⟨_,hg⟩

theorem minimum_count (d : Degrees s m D) : Attains s (leastCount s m D) := by
  by_cases hc : s.count 1+2 ≤ s.card
  · by_cases hh : s.card ≤ m-D+s.count 1+2
    · exact minimum_core d hc hh
    have ht := hub_minimum d (by omega)
    have hl := ht.minimum d
    have hm : leastCount s m D = s.card + D - (m+1) :=
      le_antisymm hl (le_max_left _ _)
    rw [hm]
    exact ⟨1,ht⟩
  obtain ⟨ht,hf⟩ := one_center d (by omega)
  have hl := ht.minimum d
  have := d.bound
  have hm : leastCount s m D = m := by unfold leastCount at *;omega
  rw [hm]
  exact ⟨_,ht⟩

theorem least_count (d : Degrees s m D) : IsLeast {b | Attains s b} (leastCount s m D) :=
  ⟨minimum_count d,by rintro b ⟨c,h⟩; exact h.minimum d⟩

theorem least_connected (d : Degrees s m D) (hm : s.card ≤ m+1) :
    IsLeast {b | Parts b 1 s} (leastConnected s m D) := by
  by_cases hn : m+1 = s.card
  · unfold leastConnected
    rw [ite_eq_left hn]
    refine ⟨tree_case d hn,?_⟩
    intro b hb
    change Parts b 1 s at hb
    have := d.total
    have := hb.forest_bound.2 (by omega)
    omega
  have hk : s.card ≤ m := by omega
  exact ⟨minimum_connected d hk,fun _ hb => Parts.minimum_connected hb d hk⟩

theorem connected_iff (d : Degrees s m D) : (∃ b, Parts b 1 s) ↔ s.card ≤ m+1 := by
  constructor
  · rintro ⟨b,h⟩
    have := h.forest_bound.1
    have := d.total
    omega
  intro h
  exact ⟨_,(least_connected d h).1⟩

end SeparableParts
