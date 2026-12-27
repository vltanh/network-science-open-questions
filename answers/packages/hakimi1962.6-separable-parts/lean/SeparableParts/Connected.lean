module

public import SeparableParts.TwoStep

@[expose] public section

open Multiset
open scoped Classical

namespace SeparableParts


variable {s : Multiset ℕ} {m D b : ℕ}

theorem Eligible.ready (h : Eligible s b) : Ready s b := by
  by_cases hi : Interior s b
  · by_cases he : TwoMarked s
    · exact .inl (h.marked he)
    by_cases h2 : b=2
    · subst b
      exact .inl (low_two h hi he)
    have hb : 3 ≤ b := by have := hi.1;omega
    have hn := h.rank
    obtain ⟨x,D,t,rfl,hd,ho⟩ := ordered (s:=s) (by omega)
    have hx := h.positive x (mem_cons_self ..)
    by_cases h1 : x=1
    · subst x
      exact leaf_ready h hi hb ho
    have hmin : ∀ z ∈ x ::ₘ D ::ₘ t, 2 ≤ z := by
      intro z hz
      simp only [mem_cons] at hz
      rcases hz with rfl | rfl | hz
      · omega
      · omega
      have := ho z hz
      omega
    have hh : 3 ≤ high (x ::ₘ D ::ₘ t) := by
      by_contra! hw
      exact he (two_marked (by omega) hmin (by omega))
    by_cases hx2 : x=2
    · subst x
      exact two_ready h hi hb ho hh
    by_cases hc : x=D
    · left
      apply h.constant (x:=x) (by omega) (by omega)
      intro z hz
      simp only [mem_cons] at hz
      rcases hz with hz | hz | hz
      · omega
      · omega
      have := ho z hz
      omega
    exact large_ready h hi hb (by omega) (by omega) ho
  exact .inl (h.boundary hi)

theorem eligible_parts {s : Multiset ℕ} {b : ℕ} (h : Eligible s b) : Parts b 1 s := by
  have hb := h.leaves
  rcases h.ready with h' | ⟨x,y,t,rfl,hx,hy,h'⟩
  · exact h'
  have ht := Parts.leaf hx (eligible_parts h')
  rwa [Nat.add_sub_of_le hy.le,Nat.sub_add_cancel (by omega : 1 ≤ b)] at ht
termination_by b
decreasing_by omega

theorem low_connected (hn : b+3 ≤ s.card) (hm : 2*s.card ≤ s.sum) :
    Parts b 1 s ↔ Eligible s b :=
  ⟨fun h => h.eligible hn hm,eligible_parts⟩

def ConnectedTest (s : Multiset ℕ) (m D b : ℕ) : Prop :=
  (b+1 = s.card ∧ AtRank s) ∨
  (b+2 = s.card ∧ D < m ∧ 2*s.card ≤ s.sum/s.gcd+3 ∧
     s.sum/s.gcd ≠ 2*s.card-2 ∧ ¬Blocked s) ∨ Eligible s b

theorem connected_spectrum (d : Degrees s m D) (b : ℕ) :
    Parts b 1 s ↔ ConnectedTest s m D b := by
  constructor
  · intro h
    have hu := h.rank
    by_cases h1 : b+1 = s.card
    · exact .inl ⟨h1,d.at_rank.mpr (h.tree rfl h1.symm)⟩
    by_cases h2 : b+2 = s.card
    · have hh := h
      rw [show b = s.card-2 by omega] at hh
      exact .inr (.inl ⟨h2,(connected_near_iff d).mp hh⟩)
    have hs : 2*s.card ≤ s.sum := by
      have := h.forest_bound
      have := h.even
      omega
    exact .inr (.inr (h.eligible (by omega) hs))
  rintro (⟨hn,ht⟩ | ⟨hn,h⟩ | h)
  · have hh := (d.at_rank.mp ht).parts
    rwa [show s.card-1 = b by omega] at hh
  · have hh := (connected_near_iff d).mpr h
    rwa [show s.card-2 = b by omega] at hh
  exact eligible_parts h

end SeparableParts
