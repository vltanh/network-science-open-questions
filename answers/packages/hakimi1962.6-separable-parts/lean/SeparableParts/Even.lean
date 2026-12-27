module

public import SeparableParts.HubMinimum

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {m D n : ℕ}

theorem all_twos (hn : 2 ≤ n) : Block (replicate n 2) := by
  constructor <;> simp [Positive,mem_replicate] <;> omega

theorem pairs_or_triangle {n : ℕ} (hn : 2 ≤ n) : Attains (replicate n 2) (n/2) := by
  by_cases hh : n ≤ 3
  · rw [show n/2 = 1 by omega]
    exact ⟨_,(all_twos hn).single⟩
  obtain ⟨c,hc⟩ := pairs_or_triangle (n:=n-2) (by omega)
  have hs := Parts.isolated (bundle (x:=2) (by decide)) hc
  rw [cons_add,cons_add,zero_add,← replicate_succ,← replicate_succ,
    show n-2+1+1 = n by omega,show (n-2)/2+1 = n/2 by omega] at hs
  exact ⟨_,hs⟩
termination_by n
decreasing_by omega

theorem even_counts {s : Multiset ℕ} {m : ℕ} (hn : 2 ≤ s.card)
    (hp : Positive s) (hd : Divides 2 s) (hs : s.sum = 2*m)
    (hm : ∀ z ∈ s, z ≤ m) (ht : m+2 ≤ 2*s.card) :
    Attains s (m/2) ∧ Parts (m+1-s.card) 1 s := by
  have hl : ∀ z ∈ s, 2 ≤ z := fun z hz => Nat.le_of_dvd (hp z hz) (hd z hz)
  by_cases h : ∀ z ∈ s, z = 2
  · have he := eq_replicate_of_mem h
    have hu := congrArg sum he
    simp at hu
    have hx : m = s.card := by omega
    rw [hx,show s.card+1-s.card = 1 by omega]
    exact ⟨by rw [he,card_replicate];exact pairs_or_triangle hn,by rw [he];exact (all_twos hn).single⟩
  obtain ⟨x,D,t,rfl,hD,ho⟩ := ordered hn
  have hx := hl x (mem_cons_self ..)
  have hD' : 4 ≤ D := by
    have hd' := hd D (by simp)
    by_contra! hw
    apply h
    intro z hz
    simp only [mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · omega
    · omega
    have := ho z hz
    omega
  have hx' : x = 2 := by
    have hd' := hd x (mem_cons_self ..)
    by_contra! hw
    have hb : ∀ z ∈ x ::ₘ D ::ₘ t, 4 ≤ z := by
      intro z hz
      simp only [mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      have := ho z hz
      omega
    have := card_mul_le hb
    omega
  subst x
  have hmax := hm D (by simp)
  simp only [card_cons,sum_cons] at hn hs ht
  have hm' : ∀ z ∈ (D-2) ::ₘ t, z ≤ m-2 := by
    intro z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    have hr := repeat_bound hz (fun z hz => (ho z hz).1)
    have := (ho z hz).2
    omega
  simp only [positive_cons] at hp
  simp only [divides_cons] at hd
  have ht' : t.card ≤ m-3 := by
    have := card_mul_le (s:=t) (x:=2) (fun z hz => (ho z hz).1)
    omega
  obtain ⟨⟨c,hu⟩,hc⟩ := even_counts (s:=(D-2) ::ₘ t) (m:=m-2)
    (by rw [card_cons];omega)
    (positive_cons.mpr ⟨by omega,hp.2.2⟩)
    (divides_cons.mpr ⟨Nat.dvd_sub hd.2.1 (dvd_refl _),hd.2.2⟩)
    (by rw [sum_cons]; omega) hm' (by rw [card_cons];omega)
  have hu' := Parts.leaf (x:=2) (by decide) hu
  have hc' := Parts.leaf (x:=2) (by decide) hc
  rw [Nat.add_sub_of_le (by omega : 2 ≤ D),show (m-2)/2+1 = m/2 by omega] at hu'
  rw [Nat.add_sub_of_le (by omega : 2 ≤ D),card_cons] at hc'
  refine ⟨⟨c,hu'⟩,?_⟩
  simp only [card_cons]
  convert hc' using 1
  omega
termination_by m
decreasing_by omega

end SeparableParts
