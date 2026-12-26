module

public import UnlabelledBlocks.Orbits

/-! The orbit product coefficient counts invariant subsets of admissible edges. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {G A : Type} [Group G] [Fintype G] [DecidableEq A] [MulAction G A]

variable {g : G} {E X : Finset A} {F S : Finset (Finset A)} {m : ℕ}

private theorem cycle_subset (h : g • X = X) {x : A} (hx : x ∈ X) :
    copies (Subgroup.zpowers g) x ⊆ X := by
  have hs : Subgroup.zpowers g ≤ MulAction.stabilizer G X :=
    Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)
  intro y hy
  obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.mp (mem_copies.mp hy)
  have hu : (u.val : G) • X = X := MulAction.mem_stabilizer_iff.mp (hs u.property)
  rw [Subgroup.smul_def, ← hu]
  exact smul_mem_smul_finset hx

theorem cycle_partition (h : S ⊆ E.image (copies (Subgroup.zpowers g))) :
    #(S.biUnion id) = ∑ O ∈ S, #O := by
  apply card_biUnion
  intro C hC D hD hne
  obtain ⟨x, _, rfl⟩ := mem_image.mp (h hC)
  obtain ⟨y, _, rfl⟩ := mem_image.mp (h hD)
  exact disjoint_left.mpr fun _ hx hy =>
    hne ((copies_eq.mpr hx).symm.trans (copies_eq.mpr hy))

private theorem recover_selection (h : S ⊆ E.image (copies (Subgroup.zpowers g))) :
    (S.biUnion id).image (copies (Subgroup.zpowers g)) = S := by
  ext O
  constructor
  · intro hO
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
    obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp (h hC)
    rw [copies_eq.mpr hxC]
    exact hC
  · intro hO
    obtain ⟨x, _, rfl⟩ := mem_image.mp (h hO)
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨_, hO, self_mem_copies _ x⟩)

theorem recover_fixed (h : g • X = X) :
    (X.image (copies (Subgroup.zpowers g))).biUnion id = X := by
  refine Subset.antisymm (biUnion_subset.mpr ?_) ?_
  · intro O hO
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hO
    exact cycle_subset h hx
  · exact fun x hx => mem_biUnion.mpr ⟨_, mem_image_of_mem _ hx, self_mem_copies _ x⟩

private theorem selected_subset (h : S ∈ selections g E F m) :
    S ⊆ E.image (copies (Subgroup.zpowers g)) :=
  (mem_powerset.mp (mem_filter.mp h).1).trans (filter_subset _ _)

private theorem selected_fixed (h : S ⊆ E.image (copies (Subgroup.zpowers g))) :
    g • S.biUnion id = S.biUnion id := by
  apply eq_of_subset_of_card_le _ (by rw [card_smul_finset])
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp hx
  obtain ⟨O, hO, hyO⟩ := mem_biUnion.mp hy
  obtain ⟨z, _, rfl⟩ := mem_image.mp (h hO)
  refine mem_biUnion.mpr ⟨_, hO, mem_copies.mpr ?_⟩
  let t : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  exact MulAction.mem_orbit_of_mem_orbit t (mem_copies.mp hyO)

/-- Expanding the admissible cycle product by selecting its monomials. -/
theorem selection_coefficient (g : G) (E : Finset A) (hE : g • E = E)
    (F : Finset (Finset A)) (m : ℕ) :
    #(selections g E F m) =
      #{X ∈ E.powersetCard m | g • X = X ∧ ∀ D ∈ F, Disjoint D X} := by
  refine card_bij' (fun S _ => S.biUnion id)
    (fun X _ => X.image (copies (Subgroup.zpowers g))) ?_ ?_ ?_ ?_
  · intro S hS
    have h := selected_subset hS
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨biUnion_subset.mpr ?_, ?_⟩,
      selected_fixed h, ?_⟩
    · intro O hO
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (h hO)
      exact cycle_subset hE hx
    · exact (cycle_partition h).trans (mem_filter.mp hS).2
    · intro D hD
      refine disjoint_right.mpr ?_
      intro x hx
      obtain ⟨O, hO, hxO⟩ := mem_biUnion.mp hx
      have hO' := mem_powerset.mp (mem_filter.mp hS).1 hO
      exact disjoint_right.mp ((mem_filter.mp hO').2 D hD) hxO
  · intro X hX
    obtain ⟨hm, hfix, hmiss⟩ := mem_filter.mp hX
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hm
    refine mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr ?_), ?_⟩
    · intro x hx
      refine mem_filter.mpr ⟨mem_image_of_mem _ (hsub hx), fun D hD => ?_⟩
      exact disjoint_of_subset_right (cycle_subset hfix hx) (hmiss D hD)
    · rw [← cycle_partition (image_mono (f := copies (Subgroup.zpowers g)) hsub),
        recover_fixed hfix, hsize]
  · exact fun _ h => recover_selection (selected_subset h)
  · exact fun _ h => recover_fixed (mem_filter.mp h).2.1

end

end UnlabelledBlocks
