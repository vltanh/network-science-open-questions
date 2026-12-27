module

public import HakimiBonds.Cuts

@[expose] public section

open Finset
open scoped Classical

namespace HakimiBonds



variable {A B H : Adj} {V U W S T : Finset ℕ} {d : ℕ → ℕ} {x y m t : ℕ}
  {C D E : Finset Pair} {p : Pair}

theorem shore_ne (hv : V.Nonempty) (S : Finset ℕ) : S ≠ V \ S := by
  obtain ⟨x,hx⟩ := hv
  intro h
  have ht : x ∈ S ↔ x ∈ V \ S := by exact h ▸ Iff.rfl
  simp only [mem_sdiff,hx,true_and] at ht
  tauto

theorem cut_empty (A : Adj) (V : Finset ℕ) : cut A V ∅ = ∅ := by
  ext p
  simp [cross]

theorem cut_self (A : Adj) (V : Finset ℕ) : cut A V V = ∅ := by
  simpa only [sdiff_empty,cut_empty] using cut_compl A V ∅

theorem count_from_shores (hv : V.Nonempty) (F : Finset (Finset ℕ))
    (h : ∀ C ∈ bonds A V, ∃ S ∈ F, cut A V S = C ∧ V \ S ∈ F) :
    2 * beta A V ≤ F.card := by
  have hle : ∑ _C ∈ bonds A V, 2 ≤
      ∑ C ∈ bonds A V, (F.filter (fun S => cut A V S = C)).card := by
    apply sum_le_sum
    intro C hC
    obtain ⟨S,hs,rfl,ht⟩ := h C hC
    have hu : ({S,V \ S} : Finset _) ⊆ F.filter (fun T => cut A V T = cut A V S) := by
      intro T hT
      simp only [mem_insert,mem_singleton] at hT
      rcases hT with rfl|rfl
      · exact mem_filter.mpr ⟨hs,rfl⟩
      exact mem_filter.mpr ⟨ht,cut_compl ..⟩
    simpa [shore_ne hv S] using card_le_card hu
  rw [sum_card_fiberwise_eq_card_filter] at hle
  simpa [beta,Nat.mul_comm] using hle.trans (card_filter_le ..)

def proper (V : Finset ℕ) := V.powerset \ {∅,V}

theorem card_proper (hv : V.Nonempty) : (proper V).card + 2 = 2 ^ V.card := by
  have hs : ({∅,V} : Finset _) ⊆ V.powerset := by
    intro S hS
    simp only [mem_insert,mem_singleton] at hS
    rcases hS with rfl | rfl <;> simp
  have h := card_le_card hs
  have hn : (∅ : Finset ℕ) ≠ V := hv.ne_empty.symm
  simp [proper,card_sdiff_of_subset hs,hn] at h ⊢
  omega

theorem proper_of_cut (hs : S ⊆ V) (hc : (cut A V S).Nonempty) : S ∈ proper V := by
  refine mem_sdiff.mpr ⟨mem_powerset.mpr hs,?_⟩
  simp only [mem_insert,mem_singleton]
  rintro (rfl|rfl)
  · rw [cut_empty] at hc
    exact not_nonempty_empty hc
  rw [cut_self] at hc
  exact not_nonempty_empty hc

theorem beta_upper (A : Adj) (hv : V.Nonempty) : 2 * beta A V + 2 ≤ 2 ^ V.card := by
  rw [← card_proper hv]
  apply Nat.add_le_add_right
  apply count_from_shores hv
  intro C hC
  obtain ⟨hc,hp,_⟩ := mem_bonds.mp hC
  obtain ⟨S,hs,rfl⟩ := mem_cuts.mp hc
  exact ⟨S,proper_of_cut hs hp,rfl,proper_of_cut sdiff_subset ((cut_compl ..).symm ▸ hp)⟩

end HakimiBonds
