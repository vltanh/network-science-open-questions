module

public import SeparableParts.Blocked

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ}

theorem triangle_step (hn : 5 ≤ s.card) (h : Test s) :
    ∃ x y t, s = x ::ₘ y ::ₘ t ∧ 0 < x ∧ x < y ∧ Test ((y-x) ::ₘ t) := by
  obtain ⟨x,D,t,rfl,hD,ho⟩ := ordered (s:=s) (by omega)
  obtain ⟨_,h2,hs,hr,hb⟩ := h
  have hx := (hs x (mem_cons_self ..)).1
  have hl := budget_nonconstant (by omega) hx hD ho hr
  simp only [card_cons] at hn
  have hk : 3 ≤ t.card := by omega
  have hs' := peel_strict hk hx hl ho hs
  have alt : (∃ y u, t = y ::ₘ u ∧ x < y ∧ Test ((y-x) ::ₘ D ::ₘ u)) →
      ∃ x' y t', x ::ₘ D ::ₘ t = x' ::ₘ y ::ₘ t' ∧ 0 < x' ∧ x' < y ∧ Test ((y-x') ::ₘ t') := by
    rintro ⟨y,u,rfl,hy,ht⟩
    exact ⟨x,y,D ::ₘ u,by rw [cons_swap D],hx,hy,ht⟩
  by_cases ht : Budget ((D-x) ::ₘ t)
  · by_cases hf : Blocked ((D-x) ::ₘ t)
    · exact alt (blocked_exchange hl hx ho hr hb hf h2)
    exact ⟨x,D,t,rfl,hx,hl,by simp only [card_cons]; omega,peel_even hl h2,hs',ht,hf⟩
  exact alt (exchange_test hk hl hx ho hs' hr ht h2)

theorem triangle_of_test {s : Multiset ℕ} (h : Test s) : Triangle s := by
  have hn := h.1
  by_cases h3 : s.card = 3
  · exact order_three h3 h.2.1 h.2.2.1
  by_cases h4 : s.card = 4
  · obtain ⟨x,D,t,rfl,hD,ho⟩ := ordered (s:=s) (by omega)
    obtain ⟨_,h2,hs,hr,hb⟩ := h
    have hl := budget_nonconstant h4.ge (hs x (mem_cons_self ..)).1 hD ho hr
    exact order_four h4 h2 hs hb ⟨x,by simp,D,by simp,hl⟩
  obtain ⟨x,y,t,rfl,hx,hy,h'⟩ := triangle_step (by omega) h
  exact reattach hx hy (triangle_of_test h')
termination_by s.card
decreasing_by simp_all only [card_cons]; omega

theorem triangle_iff (s : Multiset ℕ) : Triangle s ↔ Test s :=
  ⟨Triangle.necessary,triangle_of_test⟩

theorem triangle_normalized (s : Multiset ℕ) :
    Triangle s ↔ 3 ≤ s.card ∧ 2 ∣ s.sum ∧ Strict s ∧
      2*s.card - 3 ≤ s.sum / s.gcd ∧ s.sum / s.gcd ≠ 2*s.card - 2 ∧ ¬Blocked s := by
  rw [triangle_iff,Test]
  by_cases h : 3 ≤ s.card ∧ Strict s
  · obtain ⟨z,hz⟩ := exists_mem_of_ne_zero (card_pos.mp (show 0 < s.card by omega))
    have hg : 0 < s.gcd := by
      by_contra! h'
      have hd := Multiset.gcd_dvd hz
      rw [show s.gcd = 0 by omega,zero_dvd_iff] at hd
      exact (h.2 z hz).1.ne' hd
    rw [budget_gcd h.1 (fun z hz => (h.2 z hz).1),
      room_normalized h.1 _ hg (fun _ hz => Multiset.gcd_dvd hz)]
    exact by tauto
  tauto

end SeparableParts
