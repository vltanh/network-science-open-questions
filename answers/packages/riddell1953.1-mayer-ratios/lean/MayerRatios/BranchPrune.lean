module

public import MayerRatios.BranchBelow

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : Tree ι} {i j x y : ι}

def site (t : Tree ι) (i : ι) : Trunk (descendants t (some i)) :=
  ⟨i,(prune t i).unselected rfl⟩

lemma site_eq (t : Tree ι) (i : ι) :
    some (site t i) = outside (descendants t (some i)) (some i) := by
  simp [site,outside,(prune t i).unselected rfl]

lemma assembly (t : Tree ι) (i : ι) :
    glue _ (prune t i).branch (prune t i).trunk (some (site t i)) = t := by
  rw [site_eq,(prune t i).restore]

lemma mark_above (hx : x ∈ limb t i) :
    ∃ p, Graft.attach _ (some (site t i)) p = some x := by
  rw [site_eq]
  exact stem_mark (prune t i) (limb_iff.mp hx)

lemma parent_remains (j : Trunk (descendants t (some i))) (hj : t.parent j.val = none) :
    (prune t i).trunk.parent j = none := by
  simp [Cut.trunk,hj,outside]

lemma unique_site (j : Trunk (descendants t (some i))) (hj : j.val ∈ limb t i) :
    j = site t i :=
  Subtype.ext ((limb_iff.mp hj).resolve_right j.property)

lemma single_cover (hi : t.parent i = none) (hall : ∀ w, w ∈ limb t i) (x : ι) :
    ∃ p : Single ι, stemTree p = t ∧ stemMark p = some x := by
  let U := descendants t (some i)
  have hs (j : Trunk U) := unique_site j (hall j.val)
  have ht : (prune t i).trunk = rootStar _ := by
    apply parent_injective
    funext j
    rw [hs j]
    exact parent_remains _ hi
  obtain ⟨a,ha⟩ := mark_above (hall x)
  refine ⟨⟨U,⟨(prune t i).branch,a⟩,⟨site t i,Fintype.card_eq_one_iff.mpr
    ⟨site t i,hs⟩⟩⟩,?_,ha⟩
  change glue U _ (rootStar _) (some (site t i)) = t
  rw [← ht]
  exact assembly t i

lemma two_sites {κ : Type} [Fintype κ] {a b : κ} (hne : a ≠ b)
    (hall : ∀ j : κ, j = a ∨ j = b) : Fintype.card κ = 2 := by
  have h : (univ : Finset κ) = {a,b} := by ext j; simp [hall j]
  rw [←card_univ,h,card_insert_of_notMem (by simpa using hne),card_singleton]

lemma right_cover (hi : t.parent i = none) (hj : t.parent j = none) (hne : i ≠ j)
    (hy : y ∈ limb t j) (hall : ∀ w, w = i ∨ w ∈ limb t j) :
    ∃ p : Right ι, rightTree p = t ∧ leftSite p = i ∧ rightMark p = some y := by
  let U := descendants t (some j)
  let a : Trunk U := ⟨i,clear hj hi⟩
  have hab : a ≠ site t j := fun h => hne (congrArg Subtype.val h)
  have hs (k : Trunk U) : k = a ∨ k = site t j :=
    (hall k.val).imp (fun e => Subtype.ext e) (unique_site k)
  have ht : (prune t j).trunk = rootStar _ := by
    apply parent_injective
    funext k
    rcases hs k with rfl|rfl
    · exact parent_remains a hi
    · exact parent_remains (site t j) hj
  obtain ⟨p,hp⟩ := mark_above hy
  refine ⟨⟨U,⟨(prune t j).branch,p⟩,⟨(a,site t j),hab,two_sites hab hs⟩⟩,?_,rfl,hp⟩
  change glue U _ (rootStar _) (some (site t j)) = t
  rw [← ht]
  exact assembly t j

/-- Prune the strict descendants of each child in turn, leaving the star. -/
lemma double_cover (hi : t.parent i = none) (hj : t.parent j = none) (hne : i ≠ j)
    (hx : x ∈ limb t i) (hy : y ∈ limb t j) (hall : ∀ w, w ∈ limb t i ∨ w ∈ limb t j) :
    ∃ p : Double ι, doubleTree p = t ∧ leftMark p = some x ∧ otherMark p = some y := by
  let U := descendants t (some i)
  let b : Trunk U := ⟨j,clear hi hj⟩
  let z : Trunk U := ⟨y,apart hi hj hne hy⟩
  have hn : site t i ≠ b := fun h => hne (congrArg Subtype.val h)
  have hz : z ∈ limb (prune t i).trunk b := trunk_limb (prune t i) hy
  have hs (k : Trunk U) : k = site t i ∨ k ∈ limb (prune t i).trunk b :=
    (hall k.val).imp (unique_site k) (trunk_limb (prune t i))
  obtain ⟨q,hq,hsite,hmark⟩ :=
    right_cover (parent_remains (site t i) hi) (parent_remains b hj) hn hz hs
  obtain ⟨p,hp⟩ := mark_above hx
  refine ⟨⟨U,⟨(prune t i).branch,p⟩,q⟩,?_,?_,?_⟩
  · change glue U _ (rightTree q) (some (leftSite q)) = t
    rw [hq,hsite]
    exact assembly t i
  · change Graft.attach U (some (leftSite q)) p = some x
    rwa [hsite]
  · change (rightMark q).map Subtype.val = some y
    rw [hmark]
    rfl

end
end MayerRatios.Fork
