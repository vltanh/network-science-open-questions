module

public import BalancedExchange.Matching

@[expose] public section
open Finset
namespace BalancedExchange

variable {V : Type} [DecidableEq V] [Fintype V]
  {A S T C X Y Z U W : Finset V} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

def Half (D X S : Finset V) : Prop :=
  #(S ∩ X) ≤ 2 * #(S ∩ D) + 1 ∧ 2 * #(S ∩ D) ≤ #(S ∩ X) + 1

omit [Fintype V] in
theorem Half.complement {D : Finset V} (h : Half D X S) (sub : D ⊆ X) : Half (X \ D) X S := by
  unfold Half at h ⊢
  rw [show S ∩ (X \ D) = (S ∩ X) \ (S ∩ D) by ext; grind]
  have := card_sdiff_add_card_eq_card (show S ∩ D ⊆ S ∩ X by grind)
  omega

theorem siblings (lam : Hierarchy L) (size : 1 < #X) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ ∀ S ∈ insert univ L, 1 < #(S ∩ X) → (u ∈ S ↔ v ∈ S) := by
  let M := (insert univ L).filter fun S => 1 < #(S ∩ X)
  obtain ⟨T, ht, small⟩ := M.exists_min_image card
    ⟨univ, mem_filter.mpr ⟨mem_insert_self _ _, by simpa using size⟩⟩
  obtain ⟨ht, big⟩ := mem_filter.mp ht
  obtain ⟨u, hu, v, hv, ne⟩ := one_lt_card.mp big
  obtain ⟨ut, ux⟩ := mem_inter.mp hu
  obtain ⟨vt, vx⟩ := mem_inter.mp hv
  refine ⟨u, ux, v, vx, ne, fun S hs many => ?_⟩
  have le := small S (mem_filter.mpr ⟨hs, many⟩)
  have cmp : S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := by
    rcases mem_insert.mp ht with rfl | ht
    · exact Or.inl (subset_univ S)
    rcases mem_insert.mp hs with rfl | hs
    · exact Or.inr (Or.inl (subset_univ T))
    exact lam S hs T ht
  rcases cmp with st | ts | dis
  · rw [eq_of_subset_of_card_le st le]
    exact iff_of_true ut vt
  · exact iff_of_true (ts ut) (ts vt)
  · rw [disjoint_left] at dis
    exact iff_of_false (fun h => dis h ut) (fun h => dis h vt)

/-- A laminar family can be bisected to within one simultaneously.
    See `lem:bicolor`. -/
theorem bicolor (lam : Hierarchy L) (X : Finset V) :
    ∃ D ⊆ X, ∀ S ∈ insert univ L, Half D X S := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases many : 1 < #X
    · obtain ⟨u, ux, v, vx, ne, twin⟩ := siblings lam many
      let T := (X.erase u).erase v
      have small : T ⊂ X := (erase_subset _ _).trans_ssubset (erase_ssubset ux)
      obtain ⟨D, sub, good⟩ := ih T small
      refine ⟨insert u D, insert_subset ux (sub.trans small.1), fun S hs => ?_⟩
      by_cases big : 1 < #(S ∩ X)
      · have eq := twin S hs big
        have ok := good S hs
        unfold Half at *
        by_cases hit : u ∈ S
        · have dec : #(S ∩ T) + 1 + 1 = #(S ∩ X) := by
            have a := card_erase_add_one (mem_inter.mpr ⟨hit, ux⟩)
            have b := card_erase_add_one (mem_erase.mpr
              ⟨Ne.symm ne, mem_inter.mpr ⟨eq.mp hit, vx⟩⟩)
            rw [show S ∩ T = ((S ∩ X).erase u).erase v by unfold T; ext; grind, b, a]
          have miss : u ∉ D := fun h => (mem_erase.mp (erase_subset _ _ (sub h))).1 rfl
          rw [show S ∩ insert u D = insert u (S ∩ D) by ext; grind, card_insert_of_notMem (by grind)]
          omega
        · rw [show S ∩ insert u D = S ∩ D by ext; grind, show S ∩ X = S ∩ T by
            unfold T; ext; grind]
          exact ok
      · have inc := card_le_card (show S ∩ insert u D ⊆ S ∩ X from
          inter_subset_inter (Subset.refl _) (insert_subset ux (sub.trans small.1)))
        unfold Half
        omega
    · refine ⟨∅, empty_subset _, fun S _ => ?_⟩
      have := card_le_card (show S ∩ X ⊆ X by grind)
      simp only [Half, inter_empty, card_empty]
      omega

end BalancedExchange
