module

public import SeparableParts.Shapes
public import Mathlib.Algebra.GCDMonoid.Nat

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {x y : ℕ}

theorem budget_gcd (hn : 3 ≤ s.card) (hs : ∀ z ∈ s, 0 < z) :
    Budget s ↔ Room s s.gcd := by
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < s.card by omega))
  have pos : 0 < s.gcd := by
    by_contra! h
    have hd := Multiset.gcd_dvd hz
    rw [show s.gcd = 0 by omega, zero_dvd_iff] at hd
    exact (hs z hz).ne' hd
  constructor
  · exact fun h => h _ pos (fun _ h => Multiset.gcd_dvd h)
  intro h g hg hd
  by_cases he : g = s.gcd
  · rwa [he]
  have h2 := next_multiple (Multiset.dvd_gcd.mpr hd) pos he
  have ht := Nat.mul_le_mul_left (2*s.card - 3) h2
  have hk : 3 ≤ 2*s.card := by omega
  have left := Nat.sub_add_cancel (Nat.mul_le_mul_right (2*g) hk)
  have right := Nat.sub_add_cancel (Nat.mul_le_mul_right s.gcd hk)
  rw [Nat.sub_mul, Nat.sub_mul] at ht
  have hn' := Nat.mul_le_mul_right g hn
  unfold Room at *
  constructor <;> linarith [h.1]

theorem room_normalized (hn : 3 ≤ s.card) (g : ℕ) (hg : 0 < g) (hd : Divides g s) :
    Room s g ↔ 2*s.card - 3 ≤ s.sum / g ∧ s.sum / g ≠ 2*s.card - 2 := by
  have hsum := Nat.mul_div_cancel' hd.sum
  have he : s.sum + 2*g = 2*s.card*g ↔ s.sum / g = 2*s.card - 2 := by
    have key : s.sum / g = 2*s.card - 2 ↔ s.sum / g + 2 = 2*s.card := by omega
    rw [key]
    constructor
    · intro hh
      apply Nat.mul_right_cancel hg
      nlinarith
    · intro hh
      nlinarith [congrArg (fun t : ℕ => t*g) hh]
  unfold Room
  unfold Ne
  rw [he, Nat.le_div_iff_mul_le hg, Nat.sub_mul, Nat.sub_le_iff_le_add]

theorem core_budget (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Budget ((a+b) ::ₘ (b+c) ::ₘ (c+a) ::ₘ 0) := by
  intro g hg hd
  simp only [divides_cons] at hd
  rcases hd with ⟨hab,hbc,hca,_⟩
  have ha' := Nat.le_of_dvd (show 0 < 2*a by omega)
    (show g ∣ 2*a by
      rw [show 2*a = (a+b)+(c+a)-(b+c) by omega]
      exact Nat.dvd_sub (Nat.dvd_add hab hca) hbc)
  have hb' := Nat.le_of_dvd (show 0 < 2*b by omega)
    (show g ∣ 2*b by
      rw [show 2*b = (a+b)+(b+c)-(c+a) by omega]
      exact Nat.dvd_sub (Nat.dvd_add hab hbc) hca)
  have hc' := Nat.le_of_dvd (show 0 < 2*c by omega)
    (show g ∣ 2*c by
      rw [show 2*c = (b+c)+(c+a)-(a+b) by omega]
      exact Nat.dvd_sub (Nat.dvd_add hbc hca) hab)
  simp only [Room, card_cons, card_zero, sum_cons, sum_zero]
  refine ⟨by omega,fun he => ?_⟩
  have hd : g ∣ a+b+c := by
    rw [show a+b+c = 2*g by omega]
    exact dvd_mul_left _ _
  have hl : g ≤ a := Nat.le_of_dvd ha ((Nat.dvd_add_right hbc).mp (by
    rwa [show b+c+a = a+b+c by omega]))
  have hm : g ≤ b := Nat.le_of_dvd hb ((Nat.dvd_add_right hca).mp (by
    rwa [show c+a+b = a+b+c by omega]))
  have hr := Nat.le_of_dvd hc ((Nat.dvd_add_right hab).mp hd)
  omega

theorem leaf_budget (hx : 0 < x) (h : Budget (y ::ₘ s)) :
    Budget (x ::ₘ (x+y) ::ₘ s) := by
  intro g hg hd
  simp only [divides_cons] at hd
  specialize h _ hg (divides_cons.mpr ⟨(Nat.dvd_add_right hd.1).mp hd.2.1,hd.2.2⟩)
  simp only [Room, sum_cons, card_cons] at h ⊢
  by_cases he : g = x
  · subst x
    constructor
    · linarith [h.1]
    · intro hf
      apply h.2
      linarith
  have h2 := next_multiple hd.1 hx he
  constructor <;> linarith [h.1]

end SeparableParts
