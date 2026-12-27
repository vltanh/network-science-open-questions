module

public import SeparableParts.Degrees

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {b c x y m D k : ℕ}

theorem hub_block (hn : 0 < s.card) (hl : ∀ z ∈ s, 2 ≤ z) :
    Block ((s.sum + 2 - 2*s.card) ::ₘ s) := by
  have hb : 2*s.card ≤ s.sum := by simpa [mul_comm] using card_mul_le hl
  have hm : ∀ z ∈ s, z + 2*s.card ≤ s.sum+2 := by
    intro z hz
    obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
    have ht := card_mul_le (s:=t) (x:=2) (fun v hv => hl v (mem_cons_of_mem hv))
    rw [card_cons,sum_cons]
    omega
  constructor
  · rw [card_cons]
    omega
  · exact positive_cons.mpr ⟨by omega,fun z hz => by have := hl z hz;omega⟩
  · rw [sum_cons]
    omega
  · intro _ z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    exact hl z hz
  intro z hz
  rw [card_cons,sum_cons]
  rcases mem_cons.mp hz with rfl | hz
  · omega
  have := hm z hz
  omega

theorem hub_minimum (d : Degrees s m D)
    (h : m-D + s.count 1 + 2 < s.card) :
    Parts (s.card + D - (m+1)) 1 s := by
  obtain ⟨v,he,hv⟩ := d.split
  have hc := congrArg card he
  rw [card_add,card_replicate] at hc
  have hD : D ∈ v := by
    obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < v.card by omega))
    have hl := (hv z hz).trans (d.dominates z (by rw [he]; exact mem_add.mpr (.inr hz)))
    have ht := d.top
    rw [he] at ht
    exact (mem_add.mp ht).resolve_left (by simp [mem_replicate]; omega)
  obtain ⟨w,rfl⟩ := exists_cons_of_mem hD
  rw [card_cons] at hc
  obtain ⟨u,w,rfl,hu⟩ := take_entries (s:=w) (k:=m-D+1) (by omega)
  rw [card_add] at hc
  have hcore := hub_block (s:=u) (by omega)
    (fun z hz => hv z (mem_cons_of_mem (mem_add.mpr (.inl hz))))
  have hp : Positive (w+replicate (s.count 1) 1) := by
    have ht := d.positive
    rw [he] at ht
    simp only [positive_add,positive_cons] at ht
    exact positive_add.mpr ⟨ht.2.2.2,ht.1⟩
  have ht := hcore.single.star hp
  have hs := congrArg sum he
  rw [sum_add,sum_cons,sum_add] at hs
  rw [d.total] at hs
  have := d.bound
  have hmin := card_mul_le (s:=u) (x:=2)
    (fun z hz => hv z (mem_cons_of_mem (mem_add.mpr (.inl hz))))
  have hd : u.sum + 2 - 2*u.card + (w+replicate (s.count 1) 1).sum = D := by
    rw [sum_add]
    omega
  rw [hd, ← add_assoc, add_comm (u+w), ← add_cons, ← he] at ht
  have hk : 1+(w+replicate (s.count 1) 1).card = s.card + D - (m+1) := by
    rw [card_add,card_replicate]
    omega
  rwa [hk] at ht

theorem fan (hx : 0 < x) : Parts x 1 (x ::ₘ replicate x 1) := by
  have hp : Positive (replicate (x-1) 1) := by simp [Positive,mem_replicate]
  have ht := (bundle (x:=1) (by decide)).single.star hp
  rw [card_replicate,sum_replicate,show (x-1) • (1:ℕ) = x-1 by simp,
      show 1+(x-1) = x by omega] at ht
  have he : 1 ::ₘ 0 + replicate (x-1) 1 = replicate x 1 := by
    rw [cons_add,zero_add,← replicate_succ,Nat.sub_add_cancel hx]
  rwa [he] at ht

theorem one_center (d : Degrees s m D) (h : s.card ≤ s.count 1 + 1) :
    Parts m (1+(m-D)) s ∧ s.card = m+(1+(m-D)) := by
  have ht : s = D ::ₘ replicate (s.card-1) 1 := by
    obtain ⟨v,he⟩ := exists_cons_of_mem d.top
    rw [he,card_cons,Nat.add_sub_cancel]
    apply (cons_inj_right _).mpr
    have hp := d.positive
    have hh := d.dominates
    rw [he] at hp hh h
    rw [card_cons,count_cons] at h
    by_cases hD : 1 = D
    · apply eq_replicate_of_mem
      intro z hz
      have := hp z (mem_cons_of_mem hz)
      have := hh z (mem_cons_of_mem hz)
      omega
    rw [ite_eq_right hD] at h
    have hc := count_le_card 1 v
    exact (Multiset.le_iff_exists_add.mp ((le_count_iff_replicate_le).mp
      (show v.card ≤ v.count 1 by omega))) |>.elim fun u hu => by
        have he := congrArg card hu
        rw [card_add,card_replicate] at he
        rw [card_eq_zero.mp (show u.card = 0 by omega),add_zero] at hu
        exact hu
  have hs := congrArg sum ht
  simp [d.total] at hs
  have := d.order
  have := d.bound
  have hb := (fan (d.positive D d.top)).add_pairs (m-D)
  rw [add_cons, ← replicate_add,Nat.add_sub_of_le d.bound,
      show 2*(m-D)+D = s.card-1 by omega, ← ht] at hb
  exact ⟨hb,by omega⟩

theorem repeat_bound (hm : D ∈ s) (hl : ∀ z ∈ s, 2 ≤ z) :
    D + 2*s.card ≤ s.sum+2 := by
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hm
  have hs := card_mul_le (s:=t) (x:=2) (fun z hz => hl z (mem_cons_of_mem hz))
  simp only [sum_cons,card_cons]
  omega

end SeparableParts
