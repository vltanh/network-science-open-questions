module

public import MayerRatios.VarySlope

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Variation

/-- The characteristic map has an interior maximum at positive added mass. -/
theorem criticalPoint {d : ℕ} (hd : 0 < d) {f : Space d → ℝ}
    (hf : Repulsive f) {H : ℝ} (hH : 0 < H) :
    ∃ y ∈ Set.Ioo 0 (radius f), shiftedPoint f H y = limitingRadius f H ∧
      HasDerivAt (shiftedPoint f H) 0 y ∧ StrictMonoOn (shiftedPoint f H) (Set.Icc 0 y) := by
  obtain ⟨b,hb,hb'⟩ := susceptibility_hit hd hf hH
  let F := fun x => H*x*slope f x
  have hF : ContinuousOn F (Set.Icc 0 b) :=
    (continuousOn_const.mul continuousOn_id).mul (slope_cont hd hf hb.1.le hb.2)
  obtain ⟨y,hy,he⟩ := intermediate_value_Ioo hb.1.le hF
    (show (1:ℝ) ∈ Set.Ioo (F 0) (F b) from ⟨by simp [F],hb'⟩)
  have hy' := hy.2.trans hb.2
  change H*y*slope f y = 1 at he
  have hi : StrictMonoOn (shiftedPoint f H) (Set.Icc 0 y) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun x hx => (shift_deriv hd hf H hx.1
        (hx.2.trans_lt hy')).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(shift_deriv hd hf H hx.1.le (hx.2.trans hy')).deriv]
    exact mul_pos (sub_pos.mpr ((strictly_cross hd hf hH hx.1.le hx.2 hy').trans_eq he))
      (Real.exp_pos _)
  have ha : StrictAntiOn (shiftedPoint f H) (Set.Ico y (radius f)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
    · exact fun x hx => (shift_deriv hd hf H (hy.1.le.trans hx.1) hx.2).continuousAt.continuousWithinAt
    rw [interior_Ico]
    intro x hx
    rw [(shift_deriv hd hf H (hy.1.trans hx.1).le hx.2).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr (he ▸ strictly_cross hd hf hH hy.1.le hx.1 hx.2))
      (Real.exp_pos _)
  refine ⟨y,⟨hy.1,hy'⟩,?_,?_,hi⟩
  · symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨y,⟨hy.1,hy'⟩,rfl⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases le_total x y with h|h
    · exact hi.monotoneOn ⟨hx.1.le,h⟩ ⟨hy.1.le,le_rfl⟩ h
    · exact ha.antitoneOn ⟨le_rfl,hy'⟩ ⟨h,hx.2⟩ h
  · simpa only [he,sub_self,zero_mul] using shift_deriv hd hf H hy.1.le hy'

end
end MayerRatios
