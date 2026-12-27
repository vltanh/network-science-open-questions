module

public import SeparableParts.Minimum

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y m D k g n q : ℕ}

theorem regular_triangle (hq : 3 ≤ q) (hx : 0 < x) (h : x ≤ q)
    (he : 2 ∣ x) : Block (x ::ₘ q ::ₘ q ::ₘ 0) := by
  constructor <;> simp [Positive] <;> omega

theorem regular_tail {k x : ℕ} (hk : 2 ≤ k) (hq : 3 ≤ q)
    (hx : x = 2 ∨ x = q-2) (he : 2 ∣ x+k*q) :
    Parts (k-1) 1 (x ::ₘ replicate k q) := by
  by_cases hb : k = 2
  · subst k
    have ht := regular_triangle (x:=x) (q:=q) hq (by omega) (by omega) (by omega)
    rw [show 2 = 1+1 by rfl,replicate_succ,replicate_succ,replicate_zero]
    exact ht.single
  have hl : q-x = 2 ∨ q-x = q-2 := by omega
  have hm : 2 ∣ q-x+(k-1)*q := by
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right q hk
    omega
  have ht := regular_tail (k:=k-1) (by omega) hq hl hm
  have hw := Parts.leaf (x:=x) (by omega) ht
  rw [Nat.add_sub_of_le (by omega : x ≤ q),← replicate_succ,Nat.sub_add_cancel (by omega : 1 ≤ k),
      Nat.sub_add_cancel (by omega : 1 ≤ k-1)] at hw
  exact hw
termination_by k
decreasing_by omega

theorem regular (hn : 5 ≤ n) (hq : 3 ≤ q) (he : 2 ∣ n*q) :
    Parts (n-3) 1 (replicate n q) := by
  have hh : 2 ∣ q-2+(n-3)*q := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right q hn
    omega
  have ht := regular_tail (k:=n-3) (by omega) hq (x:=q-2) (.inr rfl) hh
  have hd := regular_triangle (x:=2) hq (by omega) (by omega) (by decide)
  have hw := Parts.attach hd ht
  rw [Nat.add_sub_of_le (by omega : 2 ≤ q),cons_add,cons_add,zero_add,
      ← replicate_succ, ← replicate_succ, ← replicate_succ,
      show n-3+1+1+1=n by omega, Nat.sub_add_cancel (by omega : 1 ≤ n-3)] at hw
  exact hw

theorem degrees_of_bound (hn : 2 ≤ s.card) (hp : Positive s)
    (hs : s.sum = 2*m) (hm : ∀ z ∈ s, z ≤ m) :
    ∃ D, Degrees s m D := by
  obtain ⟨y,t,rfl,hy⟩ := take_max (s:=s) (by omega)
  refine ⟨y,hn,hp,hs,mem_cons_self ..,?_,hm _ (mem_cons_self ..)⟩
  intro z hz
  rcases mem_cons.mp hz with rfl | hz
  · exact le_rfl
  exact hy z hz

theorem degree_peel (d : Degrees (x ::ₘ D ::ₘ s) m D) (hn : 2 ≤ s.card)
    (h : x < D) (ho : ∀ z ∈ s, x ≤ z) :
    ∃ z, Degrees ((D-x) ::ₘ s) (m-x) z := by
  have hp := d.positive
  simp only [positive_cons] at hp
  have hb := d.bound
  have ht := d.total
  simp only [sum_cons] at ht
  apply degrees_of_bound (by rw [card_cons];omega)
    (positive_cons.mpr ⟨by omega,hp.2.2⟩) (by rw [sum_cons];omega)
  intro z hz
  rcases mem_cons.mp hz with rfl | hz
  · omega
  have hd := d.dominates z (by simp [hz])
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
  rw [card_cons] at hn
  rw [sum_cons] at ht
  have hs := card_mul_le (s:=t) (x:=x) (fun w hw => ho w (mem_cons_of_mem hw))
  have := Nat.mul_le_mul_right x (show 1 ≤ t.card by omega)
  omega

theorem ordered_degrees (d : Degrees s m D) :
    ∃ x t, s = x ::ₘ D ::ₘ t ∧ x ≤ D ∧ ∀ z ∈ t, x ≤ z ∧ z ≤ D := by
  obtain ⟨x,y,t,rfl,h,ho⟩ := ordered d.order
  have ht := d.top
  have hh := d.dominates y (by simp)
  have he : y = D := by
    simp only [mem_cons] at ht
    rcases ht with ht | ht | ht
    · omega
    · omega
    have := (ho D ht).2
    omega
  subst y
  exact ⟨x,t,rfl,h,ho⟩

theorem large_scale {s : Multiset ℕ} {m D : ℕ} (d : Degrees s m D) (hg : 3 ≤ g)
    (hd : Divides g s) : ∃ b, s.card ≤ b+3 ∧ Parts b 1 s := by
  have hl : ∀ z ∈ s, 3 ≤ z := fun z hz => hg.trans (Nat.le_of_dvd (d.positive z hz) (hd z hz))
  by_cases hn : s.card ≤ 4
  · have := card_mul_le hl
    have := d.total
    have h := minimum_connected d (by omega)
    have hpos : 0 < leastConnected s m D := by unfold leastConnected;split <;> omega
    exact ⟨_,by omega,h⟩
  obtain ⟨x,t,rfl,h,ho⟩ := ordered_degrees d
  by_cases he : x = D
  · have ht : x ::ₘ D ::ₘ t = replicate (x ::ₘ D ::ₘ t).card D := by
      apply eq_replicate_of_mem
      intro z hz
      simp only [mem_cons] at hz
      rcases hz with hz | hz | hz
      · omega
      · exact hz
      have := ho z hz
      omega
    have hs := d.even
    rw [ht,sum_replicate] at hs
    have hreg := regular (n:=(x ::ₘ D ::ₘ t).card) (by omega) (hl D d.top) (by simpa using hs)
    rw [← ht] at hreg
    exact ⟨_,by omega,hreg⟩
  have hx := d.positive x (mem_cons_self ..)
  simp only [card_cons] at hn
  obtain ⟨z,d'⟩ := degree_peel d (by omega) (by omega) (fun z hz => (ho z hz).1)
  simp only [divides_cons] at hd
  have hd' := divides_cons.mpr ⟨Nat.dvd_sub hd.2.1 hd.1,hd.2.2⟩
  obtain ⟨b,hb,hr⟩ := large_scale d' hg hd'
  have hfull := Parts.leaf hx hr
  rw [Nat.add_sub_of_le h] at hfull
  exact ⟨b+1,by simp only [card_cons] at hb ⊢; omega,hfull⟩
termination_by s.card
decreasing_by simp_all only [card_cons]; omega

end SeparableParts
