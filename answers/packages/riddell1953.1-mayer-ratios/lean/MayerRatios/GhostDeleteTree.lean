module

public import MayerRatios.GhostDefs
public import MayerRatios.GraftCut

@[expose] public section

namespace MayerRatios.Ghost.Delete

open Finset MayerRatios.Tree
open Graft (Branch Trunk)
open scoped Classical
noncomputable section

variable {ι : Type} (S : Finset ι)

abbrev Choices := Trunk S → Option (Branch S)

variable (a : Tree (Branch S)) (p : Choices S)

/-- Every parent belongs to the retained tree, including its root. -/
def destination (i : ι) : Option (Branch S) :=
  if h : i ∈ S then a.parent ⟨i,h⟩ else p ⟨i,h⟩

lemma retained (i : Branch S) : destination S a p i.val = a.parent i := by
  simp [destination,i.property]

lemma temporary (i : Trunk S) : destination S a p i.val = p i := by
  simp [destination,i.property]

/-- Attach one temporary leaf for each label outside S. -/
def enlarge : Tree ι where
  parent i := (destination S a p i).map Subtype.val
  depth i := a.level (destination S a p i) + 1
  step i := by
    cases destination S a p i with
    | none => rfl
    | some j =>
      simp only [level_some,Option.map_some,Option.elim_some,retained]
      rw [a.level_step]

lemma parent_in (i : Branch S) :
    (enlarge S a p).parent i.val = (a.parent i).map Subtype.val := by
  simp only [enlarge,retained]

lemma parent_out (i : Trunk S) :
    (enlarge S a p).parent i.val = (p i).map Subtype.val := by
  simp only [enlarge,temporary]

lemma depth_in (i : Branch S) : (enlarge S a p).depth i.val = a.depth i := by
  simp only [enlarge,retained,← level_step]

lemma injective : Function.Injective (fun c : Tree (Branch S) × Choices S =>
    enlarge S c.1 c.2) := by
  rintro ⟨u,p⟩ ⟨v,q⟩ h
  change enlarge S u p = enlarge S v q at h
  apply Prod.ext
  · apply parent_injective
    funext i
    apply Option.map_injective Subtype.val_injective
    exact (parent_in S u p i).symm.trans (h ▸ parent_in S v q i)
  · funext i
    apply Option.map_injective Subtype.val_injective
    exact (parent_out S u p i).symm.trans (h ▸ parent_out S v q i)

variable [Fintype ι]

lemma nonleaf {t : Tree ι} {i : ι} :
    i ∈ t.leavesᶜ ↔ ∃ j, t.parent j = some i := by
  simp [mem_leaves]

lemma admissible : (enlarge S a p).leavesᶜ ⊆ S := by
  intro i hi
  obtain ⟨j,hj⟩ := nonleaf.mp hi
  change (destination S a p j).map Subtype.val = some i at hj
  cases h : destination S a p j with
  | none => simp [h] at hj
  | some k =>
    rw [h,Option.map_some] at hj
    exact Option.some.inj hj ▸ k.property

variable (t : Tree ι) (ht : t.leavesᶜ ⊆ S)

include ht in
lemma parent_retained (i : ι) :
    (Graft.inside S (t.parent i)).map Subtype.val = t.parent i := by
  cases hp : t.parent i with
  | none => rfl
  | some j =>
    have hj : j ∈ S := ht (nonleaf.mpr ⟨i,hp⟩)
    simp [Graft.inside,hj]

def trim (ht : t.leavesᶜ ⊆ S) : Tree (Branch S) where
  parent i := Graft.inside S (t.parent i.val)
  depth i := t.depth i.val
  step i := by
    rw [t.level_step]
    conv_lhs => enter [1,2]; rw [← parent_retained S t ht i.val]
    cases Graft.inside S (t.parent i.val) <;> rfl

include ht in
lemma recover : ∃ c : Tree (Branch S) × Choices S, enlarge S c.1 c.2 = t := by
  refine ⟨⟨trim S t ht,fun i => Graft.inside S (t.parent i.val)⟩,parent_injective ?_⟩
  funext i
  change (destination S _ _ i).map Subtype.val = t.parent i
  unfold destination
  split <;> exact parent_retained S t ht i

lemma outside_card :
    Fintype.card (Trunk S) = Fintype.card ι - #S := by
  rw [Fintype.card_subtype_compl (fun i => i ∈ S),Fintype.card_coe]

/-- New nonleaves can only be the parents of temporary leaves. -/
lemma leaf_count : #a.leaves ≤ #(enlarge S a p).leaves := by
  let W := (univ.image p).eraseNone
  have hw : #W ≤ Fintype.card (Trunk S) :=
    (card_eraseNone_le _).trans (card_image_le.trans_eq card_univ)
  have he : (enlarge S a p).leavesᶜ ⊆ (a.leavesᶜ ∪ W).image Subtype.val := by
    intro i hi
    let j : Branch S := ⟨i,admissible S a p hi⟩
    obtain ⟨k,hk⟩ := nonleaf.mp hi
    have h : destination S a p k = some j := Option.map_injective Subtype.val_injective hk
    refine mem_image.mpr ⟨j,?_,rfl⟩
    by_cases h₁ : k ∈ S
    · refine mem_union_left _ (mem_compl.mpr fun hj => ?_)
      exact (mem_leaves a j).mp hj ⟨k,h₁⟩ ((retained S a p ⟨k,h₁⟩).symm.trans h)
    exact mem_union_right _ (mem_eraseNone.mpr (mem_image.mpr
      ⟨⟨k,h₁⟩,mem_univ _,(temporary S a p ⟨k,h₁⟩).symm.trans h⟩))
  have hi := (card_le_card he).trans (card_image_le.trans (card_union_le _ _))
  have hl := card_le_univ a.leaves
  have hs := card_le_univ S
  rw [outside_card] at hw
  rw [card_compl,card_compl] at hi
  rw [Fintype.card_coe] at hi hl
  omega

end
end MayerRatios.Ghost.Delete
