module

public import MayerRatios.GraftTree

@[expose] public section

namespace MayerRatios.Graft

open Filter Topology Finset MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ} {f : Space d → ℝ}

variable (U : Finset ι) (a : Tree (Branch U)) (b : Tree (Trunk U)) (r : Option (Trunk U))

lemma tag_trunk (z : ι → Draw d) (v : Option (Trunk U)) :
    tag z (v.map Subtype.val) = tag (z ∘ Subtype.val) v := by cases v <;> rfl

lemma pair_trunk (z : ι → Draw d) (i j : Trunk U) :
    (glue U a b r).pair f z i.val j.val = b.pair f (z ∘ Subtype.val) i j := by
  have h : i.val ≠ j.val ↔ i ≠ j := Subtype.val_injective.ne_iff
  simp only [Tree.pair,h,depth_trunk,parent_trunk,tag_trunk,point_trunk,Function.comp_apply]

lemma branch_test (z : ι → Draw d) (i j : Branch U) :
    (a.depth i = a.depth j + 1 ∧ tag z (attach U r (a.parent i)) < (z j.val).2) ↔
      (a.depth i = a.depth j + 1 ∧ tag (z ∘ Subtype.val) (a.parent i) < (z j.val).2) := by
  refine and_congr_right fun h => ?_
  cases hp : a.parent i with
  | some k => rfl
  | none =>
    have hi := a.level_step i
    rw [hp,level_none] at hi
    have hj := a.depth_pos j
    omega

lemma pair_branch (z : ι → Draw d) (i j : Branch U) :
    (glue U a b r).pair f z i.val j.val = a.pair f (z ∘ Subtype.val) i j := by
  have h : i.val ≠ j.val ↔ i ≠ j := Subtype.val_injective.ne_iff
  simp only [Tree.pair,h,depth_branch,parent_branch,point_branch,Function.comp_apply,
    add_right_inj,add_sub_add_left_eq_sub,add_assoc,branch_test]

/-- A last vertex of maximum priority on the final level. -/
def last (b : Tree (Trunk U)) (z : ι → Draw d) (r : Option (Trunk U)) : Prop :=
  ∀ j : Trunk U, b.depth j ≤ b.level r ∧
    (b.depth j = b.level r → (z j.val).2 ≤ tag z (r.map Subtype.val))

lemma last_exists [Fintype ι] (z : ι → Draw d) : ∃ r, last U b z r := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ b.level univ_nonempty
  let W := univ.filter fun i => b.level i = b.level v
  obtain ⟨r,hr,h⟩ := exists_max_image W (tag (z ∘ Subtype.val))
    ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨r,fun j => ?_⟩
  rw [(mem_filter.mp hr).2,tag_trunk]
  exact ⟨hv (some j) (mem_univ _),fun hj => h (some j) (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

lemma separated {z : ι → Draw d} (hl : last U b z r) (i : Branch U) (j : Trunk U) :
    (glue U a b r).depth j.val < (glue U a b r).depth i.val := by
  rw [depth_branch,depth_trunk]
  exact (hl j).1.trans_lt (Nat.lt_add_of_pos_right (a.depth_pos i))

lemma pair_cross_left {z : ι → Draw d} (hl : last U b z r) (i : Branch U) (j : Trunk U) :
    (glue U a b r).pair f z j.val i.val = 1 := by
  have hs := separated U a b r hl i j
  have ht : (glue U a b r).depth j.val ≠ (glue U a b r).depth i.val + 1 := by omega
  simp only [Tree.pair,hs.ne,ht,false_and,and_false,false_or,ite_false]

lemma pair_cross_right {z : ι → Draw d} (hl : last U b z r) (i : Branch U) (j : Trunk U) :
    (glue U a b r).pair f z i.val j.val = 1 := by
  have hs := separated U a b r hl i j
  have ht : ¬((glue U a b r).depth i.val = (glue U a b r).depth j.val + 1 ∧
      tag z ((glue U a b r).parent i.val) < (z j.val).2) := by
    rintro ⟨h₁,h₂⟩
    rw [depth_branch,depth_trunk] at h₁
    rw [parent_branch] at h₂
    have hi := a.level_step i
    have hj := (hl j).1
    cases hp : a.parent i with
    | some k =>
      rw [hp,level_some] at hi
      have hk := a.depth_pos k
      omega
    | none =>
      rw [hp,attach] at h₂
      exact h₂.not_ge ((hl j).2 (by omega))
  simp only [Tree.pair,hs.ne',false_and,and_false,false_or,ht,ite_false]

end
end MayerRatios.Graft
