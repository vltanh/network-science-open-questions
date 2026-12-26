module

public import RodIntegrals.Complete

/-! The only possible nontrivial active component spans the bin cut by the two levels. -/

@[expose] public section

namespace RodIntegrals

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n q : ℕ}


/-- A rank order refining the residue order. -/
def Ordered (b : Bins n q) (π : Ranks n) : Prop :=
  ∀ i j, π i ≤ π j → b i ≤ b j

theorem rank_ordered (w : Bins n q) (ρ : Ranks n) :
    Ordered (w ∘ ρ) (ρ.trans (sortRank w)) := by
  intro i j hi
  rcases hi.eq_or_lt with he | he
  · exact le_of_eq (congrArg (w ∘ ρ) ((ρ.trans (sortRank w)).injective he))
  · rw [Equiv.trans_apply, Equiv.trans_apply, sortRank_lt] at he
    exact he.elim (fun h => h.le) (fun h => h.1.le)

private theorem active_cut (o : Fin n) (π : Ranks n) (b : Bins n q) (u i j : Fin n) :
    Active ⊤ q (mesh (cut o π u) b) i j ↔ π i ≤ π u ∧ π u < π j ∧ b i = b j := by
  have hq := (b i).isLt
  constructor
  · intro he
    have hb := residue_eq _ _ _ (.rel i j he)
    have hs := he.2
    simp only [mesh, hb] at hs
    have hd : (cut o π u i).val = (cut o π u j).val + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < q by omega)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hg := (cut_gap o π u i j).mp hd
    exact ⟨hg.1, hg.2, hb⟩
  · rintro ⟨hi, hj, hb⟩
    refine ⟨(SimpleGraph.top_adj _ _).mpr (fun e => ?_), ?_⟩
    · rw [e] at hi
      exact (not_lt_of_ge hi) hj
    · simp only [mesh, (cut_gap o π u i j).mpr ⟨hi, hj⟩, hb, Nat.mul_add, Nat.mul_one]
      omega

private theorem cluster (o : Fin n) (π : Ranks n) (b : Bins n q) (ho : Ordered b π)
    (u : Fin n) {i j : Fin n}
    (he : Relation.EqvGen (Active ⊤ q (mesh (cut o π u) b)) i j) :
    i = j ∨ (b i = b u ∧ b j = b u ∧ ∃ v, b v = b u ∧ π u < π v) := by
  induction he with
  | rel i j hj =>
    obtain ⟨h1, h2, h3⟩ := (active_cut _ _ _ _ _ _).mp hj
    have hle := ho i u h1
    have hge := ho u j h2.le
    have eq : b i = b u := le_antisymm hle (h3.symm ▸ hge)
    exact Or.inr ⟨eq, h3.symm.trans eq, j, h3.symm.trans eq, h2⟩
  | refl => exact Or.inl rfl
  | symm _ _ _ ih =>
    exact ih.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr ⟨h.2.1, h.1, h.2.2⟩)
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with rfl | h1
    · exact ih2
    rcases ih2 with rfl | h2
    · exact Or.inr h1
    exact Or.inr ⟨h1.1, h2.2.1, h1.2.2⟩

/-- In a large bin only the last possible cut avoids a large component. -/
theorem small_iff_cut (o : Fin n) (π : Ranks n) (b : Bins n q) (ho : Ordered b π)
    (u : Fin n) (r : ℕ) (hr : 1 ≤ r) :
    Small ⊤ q (mesh (cut o π u) b) r ↔
      load b (b u) ≤ r ∨ ∀ v, b v = b u → π v ≤ π u := by
  constructor
  · intro hs
    by_cases hlast : ∀ v, b v = b u → π v ≤ π u
    · exact Or.inr hlast
    push Not at hlast
    obtain ⟨v, hv, hgt⟩ := hlast
    left
    refine (card_le_card ?_).trans (hs u)
    intro i hi
    have hb := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_cases hle : π i ≤ π u
    · exact .trans u v i (.rel _ _ ((active_cut _ _ _ _ _ _).mpr ⟨le_rfl, hgt, hv.symm⟩))
        (.symm _ _ (.rel _ _ ((active_cut _ _ _ _ _ _).mpr ⟨hle, hgt, hb.trans hv.symm⟩)))
    · exact .rel _ _ ((active_cut _ _ _ _ _ _).mpr ⟨le_rfl, lt_of_not_ge hle, hb.symm⟩)
  · intro hh i
    by_cases hb : b i = b u ∧ load b (b u) ≤ r
    · refine (card_le_card ?_).trans hb.2
      intro j hj
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases cluster o π b ho u (mem_filter.mp hj).2 with rfl | h
      · exact hb.1
      · exact h.2.1
    · refine le_trans (card_le_card (t := {i}) ?_) (by simpa using hr)
      intro j hj
      rw [mem_singleton]
      rcases cluster o π b ho u (mem_filter.mp hj).2 with he | ⟨hi, _, v, hv, hgt⟩
      · exact he.symm
      rcases hh with hh | hh
      · exact (hb ⟨hi, hh⟩).elim
      · exact (not_lt_of_ge (hh v hv) hgt).elim

end

end RodIntegrals
