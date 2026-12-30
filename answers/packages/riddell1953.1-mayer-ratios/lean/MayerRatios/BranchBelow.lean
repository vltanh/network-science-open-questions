module

public import MayerRatios.BranchCodes

@[expose] public section

namespace MayerRatios.Fork

open Finset MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {t : Tree ι} {v : Option ι} {U : Finset ι}
variable {i j x y : ι}

/-- Remove just the strict descendants of i, retaining i as a leaf. -/
lemma prune (t : Tree ι) (i : ι) : Cut t (some i) (descendants t (some i)) := by
  refine ⟨fun _ h => (mem_desc.mp h).lt,fun x hx => ?_,fun _ h _ hp =>
    mem_desc.mpr (.next (mem_desc.mp h) hp)⟩
  cases mem_desc.mp hx with
  | first hp => exact .inl hp
  | next h hp => exact .inr ⟨_,mem_desc.mpr h,hp⟩

lemma limb_iff : x ∈ limb t i ↔ x = i ∨ x ∈ descendants t (some i) := mem_insert

omit [Fintype ι] in
lemma stem_mark (h : Cut t (some i) U) (hm : x = i ∨ x ∈ U) :
    ∃ p : Option (Branch U), Graft.attach U (outside U (some i)) p = some x := by
  rcases hm with rfl|hm
  · exact ⟨none,h.outside_root⟩
  · exact ⟨some ⟨x,hm⟩,rfl⟩

lemma clear (hi : t.parent i = none) (hj : t.parent j = none) :
    j ∉ descendants t (some i) := by
  intro h
  have u := (mem_desc.mp h).lt
  rw [level_some,t.level_step j,t.level_step i,hi,hj] at u
  exact u.false

lemma apart (hi : t.parent i = none) (hj : t.parent j = none)
    (hne : i ≠ j) (hy : y ∈ limb t j) : y ∉ descendants t (some i) := by
  let p (z : ι) := z ≠ i ∧ z ∉ descendants t (some i)
  have start : p j := ⟨hne.symm,clear hi hj⟩
  have step {a b : ι} (ha : p a) (hp : t.parent b = some a) : p b := by
    constructor
    · rintro rfl
      rw [hi] at hp
      contradiction
    intro h
    cases mem_desc.mp h with
    | first hb => exact ha.1 (Option.some.inj (hp.symm.trans hb))
    | next hm hb =>
      have e := Option.some.inj (hp.symm.trans hb)
      exact ha.2 (e.symm ▸ mem_desc.mpr hm)
  rcases mem_insert.mp hy with rfl|hy
  · exact start.2
  suffices p y from this.2
  induction mem_desc.mp hy with
  | first hp => exact step start hp
  | next hm hp ih => exact step (ih (mem_insert_of_mem (mem_desc.mpr hm)) (mem_desc.mpr hm)) hp

omit [Fintype ι] in
lemma lower_branch (h : Cut t v U) (hi : i ∈ U) (hx : Below t (some i) x) :
    ∃ hx' : x ∈ U, Below h.branch (some ⟨i,hi⟩) ⟨x,hx'⟩ := by
  induction hx with
  | first hp =>
    refine ⟨h.child _ hi _ hp,.first ?_⟩
    simp [Cut.branch,hp,Graft.inside,hi]
  | next _ hp ih =>
    obtain ⟨ha,hh⟩ := ih
    refine ⟨h.child _ ha _ hp,.next hh ?_⟩
    simp [Cut.branch,hp,Graft.inside,ha]

lemma branch_limb (h : Cut t v U) {i x : Branch U} (hx : x.val ∈ limb t i.val) :
    x ∈ limb h.branch i := by
  rcases mem_insert.mp hx with he|hx
  · exact limb_iff.mpr (.inl (Subtype.ext he))
  obtain ⟨_,hb⟩ := lower_branch h i.property (mem_desc.mp hx)
  exact limb_iff.mpr (.inr (mem_desc.mpr hb))

omit [Fintype ι] in
lemma lower_trunk (h : Cut t v U) (hi : i ∉ U) (hx : Below t (some i) x) :
    ∀ hx' : x ∉ U, Below h.trunk (some ⟨i,hi⟩) ⟨x,hx'⟩ := by
  induction hx with
  | first hp =>
    intro hx'
    apply Below.first
    simp [Cut.trunk,hp,outside,hi]
  | next _ hp ih =>
    intro hx'
    have ha : _ ∉ U := fun ha => hx' (h.child _ ha _ hp)
    apply Below.next (ih ha)
    simp [Cut.trunk,hp,outside,ha]

lemma trunk_limb (h : Cut t v U) {i x : Trunk U} (hx : x.val ∈ limb t i.val) :
    x ∈ limb h.trunk i := by
  rcases mem_insert.mp hx with he|hx
  · exact limb_iff.mpr (.inl (Subtype.ext he))
  exact limb_iff.mpr (.inr (mem_desc.mpr (lower_trunk h i.property (mem_desc.mp hx) x.property)))

end
end MayerRatios.Fork
