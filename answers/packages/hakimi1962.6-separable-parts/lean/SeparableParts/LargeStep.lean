module

public import SeparableParts.LeafStep

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s t : Multiset ℕ} {x D b : ℕ}

theorem transform_cubic (hb : 3 ≤ b) (ht : Window (3 ::ₘ t) (b-1))
    (h3 : b ≠ 3) (h5 : b ≠ 5) (ho : ∀ z ∈ t, z=3) :
    Eligible (3 ::ₘ t) (b-1) := by
  have hn := ht.rank
  rw [card_cons] at hn
  have hh := all_threes ho 3 (by omega)
  refine ⟨ht,mixed (z:=3) (by simp) (by decide),?_,by omega,?_,by omega⟩
  · intro x y u he hx hy hu
    have h := TwoMarked.low ⟨x,y,u,he,hx,hy,hu⟩
    rw [high_cons] at h
    omega
  intro _ _
  rw [count_cons_of_ne (by decide),leaves_absent (fun z hz => by rw [ho z hz];decide)]
  decide

theorem large_ready (h : Eligible (x ::ₘ D ::ₘ t) b) (hi : Interior (x ::ₘ D ::ₘ t) b)
    (hb : 3 ≤ b) (hx : 3 ≤ x) (hD : x < D)
    (ho : ∀ z ∈ t, x ≤ z ∧ z ≤ D) : Ready (x ::ₘ D ::ₘ t) b := by
  have hw := peel_largest h.toWindow hi hb (by omega) hD ho
  have hp := parity_many hw (fun z hz => hx.trans (ho z hz).1)
  have hn := h.rank
  simp only [card_cons] at hn
  have hh : 3 ≤ high ((D-x) ::ₘ t) := by
    rw [high_cons,high_eq (fun z hz => hx.trans (ho z hz).1)]
    omega
  by_cases hm : ∃ z ∈ (D-x) ::ₘ t, 4 ≤ z
  · exact ready_peel (by omega) hD (hw.large hh hm hp)
  push Not at hm
  have ht : ∀ z ∈ t, z = 3 := fun z hz =>
    by have := (ho z hz).1;have := hm z (mem_cons_of_mem hz);omega
  obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < t.card by omega))
  have hz' : x = 3 := by have := (ho z hz).1;have := ht z hz;omega
  have h3 : 3 ∈ t := by rwa [← ht z hz]
  subst x
  have hd := hm _ (mem_cons_self ..)
  have he := h.even
  have heq : 3 ::ₘ D ::ₘ t = D ::ₘ replicate (t.card+1) 3 := by
    rw [cons_swap 3,replicate_succ,← eq_replicate_of_mem ht]
  rw [heq,sum_cons,sum_replicate] at he
  simp only [show ∀ k : ℕ, k • (3:ℕ) = k*3 by simp] at he
  rcases (show D=4 ∨ D=5 ∨ D=6 by omega) with rfl | rfl | rfl
  · by_cases h4 : b=4
    · left
      rw [heq,h4]
      exact side_four (by omega) he
    exact ready_peel (by decide) (by decide)
      (hw.leaf (by simp) (by omega))
  · by_cases h3' : b=3
    · left
      rw [heq]
      exact side_large (by omega) he (by decide) (by omega)
    exact ready_peel (by decide) (by decide)
      (hw.twos_threes hh (by simp) (by simp [h3]) (by omega))
  by_cases hc : b=3 ∨ b=5
  · left
    rw [heq]
    exact side_large (by omega) he (by decide) hc
  exact ready_peel (by decide) (by decide) (transform_cubic hb hw (by omega) (by omega) ht)

end SeparableParts
