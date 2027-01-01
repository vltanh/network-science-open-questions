module

public import ReceiverTest.Slope

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma reciprocal_limit : Tendsto (fun d : ℝ => 1/(2*d)) atTop (𝓝 0) :=
  (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop 1

private lemma slope_order {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y^2*Real.exp y*deriv meanGap y < x^2*Real.exp x*deriv meanGap x :=
  poissonSlope.2 hx (hx.trans hxy) hxy

private lemma gap_positive_derivative {x : ℝ} (hx : 0 < x) (hg : meanGap x ≤ 0) :
    0 < deriv meanGap x := by
  by_contra! h
  have hdec : StrictAntiOn meanGap (Set.Ici x) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun y hy => (diff_gap y (hx.trans_le hy)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro y hy
      have hp := hx.trans (Set.mem_Ioi.mp hy)
      exact neg_of_mul_neg_right ((slope_order hx hy).trans_le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)) (by positivity)
  have hy : x < x+1 := by linarith
  have ht : meanGap (x+1) < 0 :=
    (hdec (Set.mem_Ici.mpr le_rfl) hy.le hy).trans_le hg
  obtain ⟨y,h₁,h₂⟩ := ((eventually_gt_atTop (x+1)).and
    (reciprocal_limit.eventually_lt_const (neg_pos.mpr ht))).exists
  have ha := hdec hy.le (hy.trans h₁).le h₁
  linarith only [ha,h₂,gap_lower y (hx.trans (hy.trans h₁))]

private lemma gap_rising {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : meanGap y ≤ 0) :
    meanGap x < meanGap y := by
  have hd := gap_positive_derivative (hx.trans hxy) hy
  have hm : StrictMonoOn meanGap (Set.Icc x y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (diff_gap t (hx.trans_le ht.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      intro t ht
      have hp := hx.trans ht.1
      have hy' := hx.trans hxy
      exact pos_of_mul_pos_right ((by positivity : 0 < y^2*Real.exp y*deriv meanGap y).trans
        (slope_order hp ht.2)) (by positivity)
  exact hm ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy

/-- The exceptional positive mean is unique and the crossing is transverse.
See `lem:unique`. -/
theorem poissonUnique :
    ∃ d : ℝ, 9/20 < d ∧ d < 1/2 ∧ phi d = 1 ∧ 0 < deriv phi d ∧
      (∀ x : ℝ, 0 < x → (phi x = 1 ↔ x = d)) ∧
      (∀ x : ℝ, 0 < x → x < d → phi x < 1) ∧
      (∀ x : ℝ, d < x → 1 < phi x) := by
  have hcont : ContinuousOn phi (Set.Icc (9/20) (1/2)) :=
    poissonSlope.1.continuousOn.mono fun x hx => lt_of_lt_of_le (by norm_num) hx.1
  obtain ⟨h₁,h₂⟩ := poissonEndpoints
  obtain ⟨d,⟨hl,hu⟩,he⟩ := intermediate_value_Icc (by norm_num) hcont
    (show (1:ℝ) ∈ Set.Icc (phi (9/20)) (phi (1/2)) from ⟨h₁.le,h₂.le⟩)
  have hl' : 9/20 < d := lt_of_le_of_ne hl fun h => h₁.ne ((congrArg phi h).trans he)
  have hu' : d < 1/2 := lt_of_le_of_ne hu fun h => h₂.ne (he.symm.trans (congrArg phi h))
  have hd : 0 < d := lt_trans (by norm_num) hl'
  have hg : meanGap d = 0 := by simp [meanGap,he]
  have hleft (x : ℝ) (hx : 0 < x) (hxd : x < d) : phi x < 1 := by
    have h := (gap_rising hx hxd hg.le).trans_eq hg
    rw [meanGap,div_lt_iff₀ (by positivity)] at h
    linarith only [h]
  have hright (x : ℝ) (hdx : d < x) : 1 < phi x := by
    by_contra! h
    have hy : meanGap x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (mul_nonneg (by norm_num) (hd.trans hdx).le)
    exact (gap_rising hd hdx hy).not_ge (hy.trans_eq hg.symm)
  refine ⟨d,hl',hu',he,?_,?_,hleft,hright⟩
  · rw [(phi_deriv d hd).deriv,hg,mul_zero,zero_add]
    exact mul_pos (by positivity) (gap_positive_derivative hd hg.le)
  · intro x hx
    constructor
    · intro hv
      rcases lt_trichotomy x d with h|h|h
      · exact ((hleft x hx h).ne hv).elim
      · exact h
      · exact ((hright x h).ne hv.symm).elim
    · exact fun h => (congrArg phi h).trans he

end ReceiverTest
