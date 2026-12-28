module

public import DirectedFlips.Rules
public import DirectedFlips.Records
public import DirectedFlips.Count

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedFlips

/-- Column saturation when the common successors lack a spare, `lem:saturation`. -/
theorem saturation {V : Type} [Fintype V] [DecidableEq V] (A : V → Finset V)
    (d : ℕ) (b c x : V) (hbc : b ≠ c) (hb : b ∉ A b) (hc : c ∉ A c)
    (hx : x ∈ A b) (hn : x ∉ A c) (hxc : x ≠ c)
    (hr : ∀ i, (A i).card = d) (hi : ∀ t, (column A t).card = d)
    (hne : (A b ∩ A c).Nonempty)
    (hs : ∀ z ∈ A b ∩ A c, (A b ∪ A c).erase z ⊆ A z) :
    (A b ∩ A c).card + 1 = d ∧ ∀ t ∈ A x, t ∉ A b ∪ A c := by
  let X := A b ∩ A c
  let T := A b ∪ A c
  obtain ⟨z,hz⟩ := hne
  have hz' : z ∈ T := mem_union_left _ (mem_inter.mp hz).1
  have zl : (T.erase z).card ≤ d := (card_le_card (hs z hz)).trans_eq (hr z)
  have tx : d < T.card := by
    rw [← hr c]
    apply card_lt_card
    exact (ssubset_iff_of_subset (subset_union_right (s₁ := A b))).mpr
      ⟨x,mem_union_left _ hx,hn⟩
  have size : X.card + 1 = d := by
    rw [card_erase_of_mem hz'] at zl
    have e : T.card + X.card = d+d :=
      (card_union_add_card_inter (A b) (A c)).trans (by rw [hr, hr])
    omega
  refine ⟨size, ?_⟩
  intro t ht hT
  have xb : x ≠ b := fun e => hb (e ▸ hx)
  have xX : x ∉ X := fun e => hn (mem_inter.mp e).2
  have bX : b ∉ X := fun e => hb (mem_inter.mp e).1
  have cX : c ∉ X := fun e => hc (mem_inter.mp e).2
  have ux : x ∈ column A t := by simp [column,ht]
  have sat (S : Finset V) (h : S ⊆ column A t) (n : x ∉ S)
      (l : d ≤ S.card) : False :=
    n ((eq_of_subset_of_card_le h ((hi t).trans_le l)).symm ▸ ux)
  have supply (i) (h : i ∈ X) (e : i ≠ t) : i ∈ column A t := by
    have w : t ∈ A i := hs i h (mem_erase.mpr ⟨e.symm,hT⟩)
    simp [column,w]
  by_cases hm : t ∈ X
  · apply sat (insert b (insert c (X.erase t)))
    · intro i h
      rcases mem_insert.mp h with rfl | h
      · simp [column,(mem_inter.mp hm).1]
      rcases mem_insert.mp h with rfl | h
      · simp [column,(mem_inter.mp hm).2]
      exact supply i (mem_erase.mp h).2 (mem_erase.mp h).1
    · simp [xb,hxc,xX]
    · rw [card_insert_of_notMem (by simp [hbc,bX]),
          card_insert_of_notMem (by simp [cX]), card_erase_of_mem hm]
      have pos := card_pos.mpr (show X.Nonempty from ⟨z,hz⟩)
      omega
  obtain ⟨u,nu,eu,wu⟩ : ∃ u, u ∉ X ∧ x ≠ u ∧ t ∈ A u := by
    rcases mem_union.mp hT with q | q
    · exact ⟨b,bX,xb,q⟩
    · exact ⟨c,cX,hxc,q⟩
  apply sat (insert u X)
  · intro i h
    rcases mem_insert.mp h with rfl | h
    · simp [column,wu]
    exact supply i h fun e => hm (e ▸ h)
  · simp [eu,xX]
  · rw [card_insert_of_notMem nu, size]

end DirectedFlips
