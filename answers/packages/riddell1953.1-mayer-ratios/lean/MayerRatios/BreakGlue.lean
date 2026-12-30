module

public import MayerRatios.BreakLevel

@[expose] public section

namespace MayerRatios.Break

open Filter Topology Finset MeasureTheory MayerRatios.Tree MayerRatios.Graft
open scoped Classical
noncomputable section

variable {ι : Type} {d : ℕ}

variable (U : Finset ι) (a : Tree (Branch U)) (b : Tree (Trunk U)) (r : Option (Trunk U))
variable {z : ι → Draw d}

lemma on_trunk (i : ι) (hi : (glue U a b r).depth i ≤ b.level r) :
    ∃ j : Trunk U, j.val = i := by
  by_cases h : i ∈ U
  · let j : Branch U := ⟨i,h⟩
    change (glue U a b r).depth j.val ≤ b.level r at hi
    rw [depth_branch] at hi
    exact (hi.not_gt (Nat.lt_add_of_pos_right (a.depth_pos j))).elim
  · exact ⟨⟨i,h⟩,rfl⟩

lemma on_branch (hl : last U b z r) (i : ι) :
    i ∈ U ↔ b.level r < (glue U a b r).depth i := by
  constructor
  · intro hi
    let j : Branch U := ⟨i,hi⟩
    change b.level r < (glue U a b r).depth j.val
    rw [depth_branch]
    exact Nat.lt_add_of_pos_right (a.depth_pos j)
  · intro hi
    by_contra h
    let j : Trunk U := ⟨i,h⟩
    change b.level r < (glue U a b r).depth j.val at hi
    rw [depth_trunk] at hi
    exact hi.not_ge (hl j).1

/-- A split before the grafting level depends only on the initial block. -/
lemma stop_glue {l : ℕ} (h : l < b.level r) :
    Stop (glue U a b r) z l ↔ Stop b (z ∘ Subtype.val) l := by
  constructor
  · rintro ⟨v,⟨hv,hp⟩,hz⟩
    obtain ⟨v,rfl⟩ := on_trunk U a b r v (hv.le.trans h.le)
    rw [depth_trunk] at hv
    refine ⟨v,⟨hv,fun i hi => ?_⟩,fun i hi => hz i.val (by rwa [depth_trunk])⟩
    apply Option.map_injective (f := Subtype.val) Subtype.val_injective
    rw [← parent_trunk U a b r]
    exact hp i.val (by rwa [depth_trunk])
  · rintro ⟨v,⟨hv,hp⟩,hz⟩
    refine ⟨v.val,⟨by rwa [depth_trunk],fun i hi => ?_⟩,fun i hi => ?_⟩
    · obtain ⟨i,rfl⟩ := on_trunk U a b r i (hi.le.trans h)
      rw [depth_trunk] at hi
      rw [parent_trunk,hp i hi]
      rfl
    · obtain ⟨i,rfl⟩ := on_trunk U a b r i (hi.le.trans h.le)
      rw [depth_trunk] at hi
      exact hz i hi

lemma stop_last (hl : last U b z r) (hr : 0 < b.level r) :
    Stop (glue U a b r) z (b.level r) := by
  cases r with
  | none => simp at hr
  | some v =>
    refine ⟨v.val,⟨depth_trunk _ _ _ _ _,fun i hi => ?_⟩,fun i hi => ?_⟩
    · have hU := (on_branch U a b _ hl i).mpr (by rw [hi]; omega)
      let j : Branch U := ⟨i,hU⟩
      change (glue U a b (some v)).depth j.val = _ at hi
      rw [depth_branch] at hi
      have hj := a.level_step j
      change (glue U a b (some v)).parent j.val = _
      rw [parent_branch]
      cases hp : a.parent j with
      | none => rfl
      | some k =>
        rw [hp,level_some] at hj
        have := a.depth_pos k
        omega
    · obtain ⟨i,rfl⟩ := on_trunk U a b (some v) i hi.le
      rw [depth_trunk] at hi
      exact (hl i).2 hi

lemma first_glue (hl : last U b z r) (hr : 0 < b.level r) :
    First (glue U a b r) z (b.level r) ↔ Irred b (z ∘ Subtype.val) := by
  constructor
  · intro h i k hk hs
    have hk' := hk.trans_le (hl i).1
    exact h.2 k hk' ((stop_glue U a b r hk').mpr hs)
  · intro h
    refine ⟨stop_last U a b r hl hr,fun k hk hs => ?_⟩
    have h' := (stop_glue U a b r hk).mp hs
    cases r with
    | none => simp at hr
    | some v => exact h v k hk h'

end
end MayerRatios.Break
