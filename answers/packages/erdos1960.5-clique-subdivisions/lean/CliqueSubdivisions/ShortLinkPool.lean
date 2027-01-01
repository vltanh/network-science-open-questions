module

public import CliqueSubdivisions.ShortLinkBase

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {I : Type} [DecidableEq I]

/-- The unexposed slots are R. Complete fixed pairs occupy C, the remaining
starts are X and the target slots are Y. -/
structure Pool (τ : I → I) (Z Y C R X : Finset I) (N J : ℕ) : Prop where
  clean : C ⊆ Z
  present : C ⊆ R
  pairs : ∀ i ∈ C, τ i ∈ C ∧ τ (τ i) = i ∧ τ i ≠ i
  starts : X ⊆ R
  targets : Y ⊆ R
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z
  volume : R.card ≤ N
  loss : (R.card - C.card)*J ≤ N

variable {τ : I → I} {Z Y C R X : Finset I} {N J : ℕ} {i j : I}

/-- The current slot may be the end of a fixed pair whose other end was exposed. -/
structure Current (i : I) (Y C R X : Finset I) : Prop where
  present : i ∈ R
  start : i ∉ X
  target : i ∉ Y
  clean : i ∉ C

lemma Pool.take (h : Pool τ Z Y C R X N J) (hi : i ∈ X) :
    Pool τ Z Y C R (X.erase i) N J ∧ Current i Y C R (X.erase i) := by
  refine ⟨⟨h.clean,h.present,h.pairs,Subset.trans (erase_subset _ _) h.starts,h.targets,
    disjoint_of_subset_left (erase_subset _ _) h.xy,
    disjoint_of_subset_left (erase_subset _ _) h.xz,h.yz,h.volume,h.loss⟩,?_⟩
  exact ⟨h.starts hi, notMem_erase _ _, disjoint_left.mp h.xy hi,
    fun hc => disjoint_left.mp h.xz hi (h.clean hc)⟩

lemma Pool.clean_remaining (h : Pool τ Z Y C R X N J) (hi : Current i Y C R X) :
    C ⊆ R.erase i := by
  intro k hk
  exact mem_erase.mpr ⟨fun he => hi.clean (he ▸ hk),h.present hk⟩

lemma Pool.target_remaining (h : Pool τ Z Y C R X N J) (hi : Current i Y C R X) :
    Y ⊆ R.erase i := by
  intro k hk
  exact mem_erase.mpr ⟨fun he => hi.target (he ▸ hk),h.targets hk⟩

lemma Pool.size (h : Pool τ Z Y C R X N J) : Y.card ≤ R.card - C.card := by
  have h₁ : Y ∪ C ⊆ R := union_subset h.targets h.present
  have h₂ := card_le_card h₁
  rw [card_union_of_disjoint (disjoint_of_subset_right h.clean h.yz)] at h₂
  omega

lemma Pool.stop (h : Pool τ Z Y C R X N J) (hi : Current i Y C R X)
    (hj : j ∈ R.erase i) (hy : j ∉ Y) (hc : j ∉ C) :
    Pool τ Z Y C (rest R i j) (X.erase j) N J := by
  have hr := rest_card hi.present hj
  refine ⟨h.clean,?_,h.pairs,?_,?_,disjoint_of_subset_left (erase_subset _ _) h.xy,
    disjoint_of_subset_left (erase_subset _ _) h.xz,h.yz,(show (rest R i j).card ≤ R.card by omega).trans h.volume,
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (by omega) _)).trans h.loss⟩
  · intro k hk
    exact mem_erase.mpr ⟨fun he => hc (he ▸ hk),h.clean_remaining hi hk⟩
  · intro k hk
    obtain ⟨hk',hk⟩ := mem_erase.mp hk
    exact rest_iff.mpr ⟨hk',fun he => hi.start (he ▸ hk),h.starts hk⟩
  intro k hk
  exact mem_erase.mpr ⟨fun he => hy (he ▸ hk),h.target_remaining hi hk⟩

lemma Pool.advance (h : Pool τ Z Y C R X N J) (hi : Current i Y C R X)
    (hc : j ∈ C) :
    Pool τ Z Y (rest C j (τ j)) (rest R i j) X N J ∧
      Current (τ j) Y (rest C j (τ j)) (rest R i j) X := by
  obtain ⟨ht,ht',htj⟩ := h.pairs j hc
  have hj := h.clean_remaining hi hc
  have hr := rest_card hi.present hj
  have hc' := rest_card hc (mem_erase.mpr ⟨htj,ht⟩)
  have hsub : rest C j (τ j) ⊆ C := fun _ hk => (rest_iff.mp hk).2.2
  have hx : ∀ k ∈ C, k ∉ X := fun _ hk => disjoint_right.mp h.xz (h.clean hk)
  have hy : ∀ k ∈ C, k ∉ Y := fun _ hk => disjoint_right.mp h.yz (h.clean hk)
  refine ⟨⟨Subset.trans hsub h.clean,?_,?_,?_,?_,h.xy,h.xz,h.yz,
    (show (rest R i j).card ≤ R.card by omega).trans h.volume,?_⟩,?_⟩
  · intro k hk
    exact mem_erase.mpr ⟨(rest_iff.mp hk).2.1,h.clean_remaining hi (hsub hk)⟩
  · intro k hk
    obtain ⟨hkj',hkj,hk⟩ := rest_iff.mp hk
    obtain ⟨htk,htk',htkn⟩ := h.pairs k hk
    refine ⟨rest_iff.mpr ⟨?_,?_,htk⟩,htk',htkn⟩
    · intro he
      apply hkj
      rw [← htk',he,ht']
    intro he
    exact hkj' (by rw [← htk',he])
  · intro k hk
    exact rest_iff.mpr ⟨fun he => hx _ hc (he ▸ hk),fun he => hi.start (he ▸ hk),h.starts hk⟩
  · intro k hk
    exact rest_iff.mpr ⟨fun he => hy _ hc (he ▸ hk),fun he => hi.target (he ▸ hk),h.targets hk⟩
  · rw [show (rest R i j).card - (rest C j (τ j)).card = R.card - C.card by omega]
    exact h.loss
  exact ⟨mem_erase.mpr ⟨htj,h.clean_remaining hi ht⟩,hx _ ht,hy _ ht,notMem_erase _ _⟩

end

end CliqueSubdivisions.Short
