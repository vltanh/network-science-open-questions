module

public import MayerRatios.BranchPrune

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : Tree ι} {i j x y : ι} {v : Option ι}

def ancestor (t : Tree ι) (v a : Option ι) : Prop :=
  a = v ∨ ∃ i x, t.parent i = v ∧ x ∈ limb t i ∧ a = some x

lemma root_above (t : Tree ι) (a : Option ι) : ancestor t none a := by
  cases a with
  | none => exact .inl rfl
  | some x =>
    obtain ⟨i,hi,hx⟩ := limb_exists (below_root t x)
    exact .inr ⟨i,x,hi,hx,rfl⟩

lemma above_limb (h : x ∈ limb t i) : ancestor t (some i) (some x) := by
  rcases limb_iff.mp h with rfl|h
  · exact .inl rfl
  obtain ⟨j,hj,hx⟩ := limb_exists (mem_desc.mp h)
  exact .inr ⟨j,x,hj,hx,rfl⟩

lemma common (t : Tree ι) (a b : Option ι) :
    ∃ v, ancestor t v a ∧ ancestor t v b ∧
      ∀ i, t.parent i = v → ancestor t (some i) a → ancestor t (some i) b → False := by
  let S := univ.filter fun v => ancestor t v a ∧ ancestor t v b
  have hs : S.Nonempty := ⟨none,mem_filter.mpr ⟨mem_univ _,root_above t a,root_above t b⟩⟩
  obtain ⟨v,hv,h⟩ := exists_max_image S t.level hs
  obtain ⟨ha,hb⟩ := (mem_filter.mp hv).2
  exact ⟨v,ha,hb,fun i hi ha hb =>
    (Below.first hi).lt.not_ge (h _ (mem_filter.mpr ⟨mem_univ _,ha,hb⟩))⟩

lemma one_arm (hi : t.parent i = v) (hx : x ∈ limb t i) :
    (∃ p : Plan ι, reconstruct p = (t,some x,v)) ∧
    (∃ p : Plan ι, reconstruct p = (t,v,some x)) := by
  let U := limb t i
  have h : Cut t v U := limb_cut hi
  let r : Branch U := ⟨i,mem_insert_self _ _⟩
  let a : Branch U := ⟨x,hx⟩
  have hr : h.branch.parent r = none := by
    change Graft.inside U (t.parent i) = none
    rw [hi,h.inside_root]
  have hall (k : Branch U) : k ∈ limb h.branch r := branch_limb h k.property
  obtain ⟨p,hp,hm⟩ := single_cover hr hall a
  have he : glue U (stemTree p) h.trunk (outside U v) = t := by rw [hp,h.restore]
  have ha : Graft.attach U (outside U v) (stemMark p) = some x := by rw [hm]; rfl
  have hv : Graft.attach U (outside U v) none = v := h.outside_root
  exact ⟨⟨⟨U,.inl p,h.trunk,outside U v⟩,Prod.ext he (Prod.ext ha hv)⟩,
    ⟨⟨U,.inr (.inl p),h.trunk,outside U v⟩,Prod.ext he (Prod.ext hv ha)⟩⟩

lemma two_arms (hi : t.parent i = v) (hj : t.parent j = v) (hne : i ≠ j)
    (hx : x ∈ limb t i) (hy : y ∈ limb t j) :
    ∃ p : Plan ι, reconstruct p = (t,some x,some y) := by
  let U := limb t i ∪ limb t j
  have h : Cut t v U := (limb_cut hi).union (limb_cut hj)
  let r : Branch U := ⟨i,mem_union_left _ (mem_insert_self _ _)⟩
  let s : Branch U := ⟨j,mem_union_right _ (mem_insert_self _ _)⟩
  let a : Branch U := ⟨x,mem_union_left _ hx⟩
  let b : Branch U := ⟨y,mem_union_right _ hy⟩
  have hr : h.branch.parent r = none := by
    change Graft.inside U (t.parent i) = none
    rw [hi,h.inside_root]
  have hs : h.branch.parent s = none := by
    change Graft.inside U (t.parent j) = none
    rw [hj,h.inside_root]
  have hr' : r ≠ s := fun e => hne (congrArg Subtype.val e)
  have ha : a ∈ limb h.branch r := branch_limb h hx
  have hb : b ∈ limb h.branch s := branch_limb h hy
  have hall (k : Branch U) : k ∈ limb h.branch r ∨ k ∈ limb h.branch s :=
    (mem_union.mp k.property).imp (branch_limb h) (branch_limb h)
  obtain ⟨p,hp,hm,hn⟩ := double_cover hr hs hr' ha hb hall
  have he : glue U (doubleTree p) h.trunk (outside U v) = t := by rw [hp,h.restore]
  have hx' : Graft.attach U (outside U v) (leftMark p) = some x := by rw [hm]; rfl
  have hy' : Graft.attach U (outside U v) (otherMark p) = some y := by rw [hn]; rfl
  exact ⟨⟨U,.inr (.inr p),h.trunk,outside U v⟩,Prod.ext he (Prod.ext hx' hy')⟩

/-- A deepest common ancestor separates every ordered pair of distinct marks. -/
lemma cover (t : Tree ι) {a b : Option ι} (hne : a ≠ b) :
    ∃ p : Plan ι, reconstruct p = (t,a,b) := by
  obtain ⟨v,ha,hb,hl⟩ := common t a b
  rcases ha with rfl | ⟨i,x,hi,hx,rfl⟩ <;> rcases hb with rfl | ⟨j,y,hj,hy,rfl⟩
  · contradiction
  · exact (one_arm hj hy).2
  · exact (one_arm hi hx).1
  · have hij : i ≠ j := by
      rintro rfl
      exact hl i hi (above_limb hx) (above_limb hy)
    exact two_arms hi hj hij hx hy

end
end MayerRatios.Fork
