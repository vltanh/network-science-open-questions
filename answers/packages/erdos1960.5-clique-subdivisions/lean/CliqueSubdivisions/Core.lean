module

public import CliqueSubdivisions.Defs

/-! Monotonicity and replacement of the entire core. -/

@[expose] public section

namespace CliqueSubdivisions

open Finset
open scoped BigOperators Classical

noncomputable section

variable {n k L : ℕ}


variable {G F : SimpleGraph (Fin n)} {S : Finset (Fin n)}

theorem nbr_mem (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) :
    y ∈ nbr G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

theorem nbr_mono (he : G ≤ F) {T : Finset (Fin n)} (hst : S ⊆ T) (x : Fin n) :
    nbr G S x ⊆ nbr F T x := by
  intro y hy
  obtain ⟨hy', hxy⟩ := (nbr_mem _ _ _ _).mp hy
  exact (nbr_mem _ _ _ _).mpr ⟨hst hy', he hxy⟩

theorem subset_core (h : Thick G S) : S ⊆ core G :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _, S, hx, h⟩

theorem core_thick (G : SimpleGraph (Fin n)) : Thick G (core G) := by
  intro x hx
  obtain ⟨s, hs, ht⟩ := (mem_filter.mp hx).2
  exact (ht _ hs).trans (card_le_card (nbr_mono le_rfl (subset_core ht) x))

theorem core_mono (he : G ≤ F) : core G ⊆ core F := by
  apply subset_core
  intro x hx
  exact (core_thick G x hx).trans (card_le_card (nbr_mono he (Subset.refl _) x))

theorem supply_mono (he : G ≤ F) (d : ℕ) : supply G d ≤ supply F d := by
  apply card_le_card
  intro x hx
  obtain ⟨hi, hl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨core_mono he hi, hl.trans (card_le_card (nbr_mono he (core_mono he) x))⟩

/-- Changing internal edges while retaining minimum degree two leaves
the vertex set of the core unchanged. -/
theorem core_replacement (G F : SimpleGraph (Fin n)) (hf : Thick F (core G))
    (he : ∀ x ∉ core G, ∀ y, F.Adj x y → G.Adj x y) : core F = core G := by
  have hu : Thick G (core G ∪ core F) := by
    intro x hx
    by_cases hi : x ∈ core G
    · exact (core_thick G x hi).trans
        (card_le_card (nbr_mono le_rfl subset_union_left x))
    have hx' := (mem_union.mp hx).resolve_left hi
    refine (core_thick F x hx').trans (card_le_card ?_)
    intro y hy
    obtain ⟨hy', hxy⟩ := (nbr_mem _ _ _ _).mp hy
    exact (nbr_mem _ _ _ _).mpr ⟨mem_union_right _ hy', he x hi y hxy⟩
  exact Subset.antisymm (Subset.trans subset_union_right (subset_core hu)) (subset_core hf)

end

end CliqueSubdivisions
