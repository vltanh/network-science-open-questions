module

public import SeparableParts.TwoHubs

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y n k b q D : ℕ}

theorem contact_block (hx : 2 ≤ x) (hk : 2 ≤ s.card) (hy : 2 ≤ y) (ht : y ≤ x+1)
    (ho : ∀ z ∈ s, x ≤ z ∧ z ≤ x+1) (he : 2 ∣ y+s.sum) :
    Block (y ::ₘ s) := by
  have hm : ∀ z ∈ s, 2 ≤ z := fun z hz => hx.trans (ho z hz).1
  refine ⟨by rw [card_cons];omega,positive_cons.mpr ⟨by omega,
    fun z hz => by have := hm z hz;omega⟩,by rwa [sum_cons],?_,?_⟩
  · intro _ z hz
    rcases mem_cons.mp hz with rfl | hz
    · omega
    exact hm z hz
  intro z hz
  rw [card_cons,sum_cons]
  rcases mem_cons.mp hz with rfl | hz
  · have := card_mul_le (s:=s) (x:=x) (fun z hz => (ho z hz).1)
    have : x+2*s.card ≤ s.card*x+2 := by nlinarith
    omega
  have := ho z hz
  obtain ⟨t,rfl⟩ := exists_cons_of_mem hz
  rw [card_cons] at hk ⊢
  rw [sum_cons] at he ⊢
  have := card_mul_le (s:=t) (x:=x) (fun w hw => (ho w (mem_cons_of_mem hw)).1)
  have : x+2*t.card ≤ t.card*x+2 := by nlinarith
  omega

theorem contact_tail {x k b : ℕ} (hq : 3 ≤ q)
    (hx : x = 2 ∨ x = q-2) (he : 2 ∣ x+k*q)
    (hb : 1 ≤ b) (hk : b+1 ≤ k) (hc : q = 3 → 2 ∣ b+x+1) :
    Parts b 1 (x ::ₘ replicate k q) := by
  by_cases h1 : b = 1
  · subst b
    have ht := contact_block (s:=replicate k q) (x:=q) (y:=x)
      (by omega) (by rw [card_replicate];omega) (by omega) (by omega)
      (by simp [mem_replicate]) (by simpa)
    exact ht.single
  have hm : 2 ∣ q-x+(k-1)*q := by
    rw [Nat.sub_mul,one_mul]
    have : q ≤ k*q := by nlinarith
    omega
  have ht := contact_tail (k:=k-1) (x:=q-x) (b:=b-1) hq
    (by omega) hm (by omega) (by omega) (by intro h;specialize hc h;omega)
  have hw := Parts.leaf (x:=x) (by omega) ht
  rw [Nat.add_sub_of_le (by omega : x ≤ q),← replicate_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ k),Nat.sub_add_cancel hb] at hw
  exact hw
termination_by b
decreasing_by omega

theorem Parts.terminal (h : Parts b 1 (x ::ₘ s)) (hy : 2 ≤ y) :
    Parts (b+1) 1 ((2+x) ::ₘ y ::ₘ y ::ₘ s) := by
  have hd : Block (2 ::ₘ y ::ₘ y ::ₘ 0) := by constructor <;> simp [Positive] <;> omega
  have ht := Parts.attach hd h
  rwa [cons_add,cons_add,zero_add] at ht

theorem Parts.limb (h : Parts b 1 (x ::ₘ s)) :
    Parts (b+2) 1 ((1+x) ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ s) := by
  have ht := (Parts.leaf (x:=1) (by decide) h).terminal (y:=3) (by decide)
  simpa only [show 2+1=3 by rfl,cons_swap] using ht

theorem Parts.long_limb (h : Parts b 1 (x ::ₘ s)) :
    Parts (b+4) 1 ((1+x) ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ 3 ::ₘ s) := by
  have ht := (Parts.leaf (x:=2) (by decide)
    (Parts.leaf (x:=1) (by decide) h)).limb
  simpa only [show 2+1=3 by rfl,show 1+2=3 by rfl,cons_swap] using ht

theorem constant_connected (hq : 3 ≤ q) (he : 2 ∣ n*q) (hb : 2 ≤ b)
    (hn : b+3 ≤ n) (hc : q = 3 → b ≠ 2 ∧ b ≠ 4) :
    Parts b 1 (replicate n q) := by
  by_cases h : q=3 ∧ 2 ∣ b
  · rcases h with ⟨rfl,hh⟩
    specialize hc rfl
    have ht := contact_tail (q:=3) (x:=1) (k:=n-7) (b:=b-4)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    have hw := ht.limb.limb
    rw [show 1+(1+1) = 3 by rfl,← replicate_succ,← replicate_succ,← replicate_succ,
      ← replicate_succ,← replicate_succ,← replicate_succ,← replicate_succ,
      show n-7+1+1+1+1+1+1+1=n by omega,show b-4+2+2=b by omega] at hw
    exact hw
  have hh : 2 ∣ q-2+(n-3)*q := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right q (show 3 ≤ n by omega)
    omega
  have ht := contact_tail (q:=q) (x:=q-2) (k:=n-3) (b:=b-1) hq (.inr rfl)
    hh (by omega) (by omega) (by omega)
  have hw := ht.terminal (y:=q) (by omega)
  rw [Nat.add_sub_of_le (by omega : 2 ≤ q),← replicate_succ,← replicate_succ,
     ← replicate_succ,show n-3+1+1+1=n by omega, Nat.sub_add_cancel (by omega : 1 ≤ b)] at hw
  exact hw

theorem side_two (hn : 6 ≤ k) (he : 2 ∣ 2+k*3) :
    Parts 4 1 (2 ::ₘ replicate k 3) := by
  have ht := contact_tail (q:=3) (x:=1) (k:=k-3) (b:=2)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  have hw := ht.limb
  rw [← replicate_succ,← replicate_succ,← replicate_succ,
     show k-3+1+1+1=k by omega] at hw
  exact hw

theorem side_four (hn : 6 ≤ k) (he : 2 ∣ 4+k*3) :
    Parts 4 1 (4 ::ₘ replicate k 3) := by
  have ht := contact_tail (q:=3) (x:=2) (k:=k-2) (b:=3)
    (by decide) (by decide) (by omega) (by decide) (by omega) (by decide)
  have hw := ht.terminal (y:=3) (by decide)
  rw [← replicate_succ,← replicate_succ,show k-2+1+1=k by omega] at hw
  exact hw

theorem exceptional_block (hn : 2 ≤ k) (he : 2 ∣ x+k*3)
    (hx : x=4 ∨ x=5) : Block (x ::ₘ replicate k 3) := by
  constructor <;> simp [Positive,mem_replicate] <;> omega

theorem side_large (hn : b+2 ≤ k) (he : 2 ∣ D+k*3)
    (hD : D=5 ∨ D=6) (hb : b=3 ∨ b=5) :
    Parts b 1 (D ::ₘ replicate k 3) := by
  have ht := exceptional_block (k:=k-b) (x:=D-1) (by omega) (by omega) (by omega)
  rcases hb with rfl | rfl
  · have hw := ht.single.limb
    rw [Nat.add_sub_of_le (by omega : 1 ≤ D),← replicate_succ,← replicate_succ,
      ← replicate_succ,show k-3+1+1+1=k by omega] at hw
    exact hw
  have hw := ht.single.long_limb
  rw [Nat.add_sub_of_le (by omega : 1 ≤ D),← replicate_succ,← replicate_succ,
    ← replicate_succ,← replicate_succ,← replicate_succ,show k-5+1+1+1+1+1=k by omega] at hw
  exact hw

end SeparableParts
