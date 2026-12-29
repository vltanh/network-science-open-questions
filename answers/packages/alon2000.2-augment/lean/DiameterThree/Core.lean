module

public import DiameterThree.Upper

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DiameterThree

variable {V : Type} [Fintype V]

/-- The closed ball of radius two about any vertex dominates a graph of diameter three. See `lem:set`. -/
theorem smallSet (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (hd : Bounded G D) (hr : Three G) :
    ∃ A, Dominates G A ∧ A.card ≤ (D+1)^2 := by
  cases isEmpty_or_nonempty V with
  | inl h =>
    exact ⟨∅, fun x => isEmptyElim x, by simp⟩
  | inr h =>
    obtain ⟨o⟩ := h
    let B := fun u => insert u (G.neighborFinset u)
    have mem (u v : V) : v ∈ B u ↔ Step G u v := by
      simp [B, Step, eq_comm]
    have card (u : V) : (B u).card ≤ D+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add (hd u) (le_refl 1))
    refine ⟨(B o).biUnion B, ?_, ?_⟩
    · intro x
      obtain ⟨u, v, a,b,e⟩ := hr o x
      refine ⟨v, mem_biUnion.mpr ⟨u, (mem o u).mpr a, (mem u v).mpr b⟩, ?_⟩
      rcases e with rfl | e
      · exact Or.inl rfl
      · exact Or.inr e.symm
    · apply card_biUnion_le.trans
      have k := sum_le_card_nsmul (B o) (fun u => (B u).card) (D+1) (fun u _ => card u)
      rw [smul_eq_mul] at k
      exact k.trans (by rw [sq]; exact Nat.mul_le_mul_right _ (card o))

end DiameterThree
