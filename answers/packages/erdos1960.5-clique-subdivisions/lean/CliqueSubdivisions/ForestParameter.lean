module

public import CliqueSubdivisions.ForestLocal
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Bounds for the saddle parameter and the exponential remainders. -/

@[expose] public section

namespace CliqueSubdivisions.Forest

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

open Real

variable {z d x a : ℝ}

/-- The parameter for which the saddle point is z. -/
def parameter (z : ℝ) := z/(1-exp (-z))

structure Small (z : ℝ) : Prop where
  pos : 0 < z
  small : z ≤ 1/10000

lemma denom_pos (hz : 0 < z) : 0 < 1-exp (-z) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

lemma parameter_pos (hz : 0 < z) : 0 < parameter z := div_pos hz (denom_pos hz)

lemma parameter_eq (hz : 0 < z) : parameter z * exp (-z) = parameter z - z := by
  have he := div_mul_cancel₀ z (denom_pos hz).ne'
  unfold parameter
  linarith only [he]

lemma continuity {z : ℝ} (hz : 0 < z) : ContinuousAt parameter z := by
  exact continuousAt_id.div (continuousAt_const.sub continuousAt_id.neg.rexp) (denom_pos hz).ne'

lemma parameter_lower (hz : 0 < z) (hz' : z < 2) : 1+z/2 ≤ parameter z := by
  rw [parameter,le_div_iff₀ (denom_pos hz),exp_neg]
  have h := exp_le_two_add_div_two_sub hz.le hz'
  rw [le_div_iff₀ (by linarith only [hz'])] at h
  field_simp
  linarith only [h]

lemma parameter_upper (hz : 0 < z) : parameter z ≤ 1+z/2+z^2 := by
  rw [parameter,div_le_iff₀ (denom_pos hz),exp_neg]
  have h := expo_lower hz.le
  unfold expo at h
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-z/2+z^2 by nlinarith [sq_nonneg (z-1)]),
    show 0 ≤ z^3 by positivity,show 0 ≤ z^4 by positivity]

lemma Small.lower (h : Small z) : 1+z/2 ≤ parameter z :=
  parameter_lower h.pos (by linarith only [h.small])

lemma Small.upper (h : Small z) : parameter z ≤ 1+501*z/1000 := by
  linarith only [parameter_upper h.pos, mul_le_mul_of_nonneg_right h.small h.pos.le, h.pos]

lemma Small.one (h : Small z) : 1 ≤ parameter z := by linarith only [h.lower,h.pos]

lemma Small.two (h : Small z) : parameter z ≤ 2 := by linarith only [h.upper,h.small]

lemma Small.mu (h : Small z) : 1/2 ≤ parameter z * exp (-z) ∧
    parameter z * exp (-z) ≤ 1-z/3 := by
  rw [parameter_eq h.pos]
  constructor <;> linarith only [h.lower,h.upper,h.small,h.pos]

lemma expo_cubic (hx : |x| ≤ 1) : expo x ≤ x^2/2 + |x|^3/4 := by
  have h := (abs_le.mp (exp_bound hx (n := 3) (by norm_num))).2
  norm_num [sum_range_succ] at h
  unfold expo
  linarith only [h,show 0 ≤ |x|^3 by positivity]

lemma expo_small (hx : 0 ≤ x) (hx' : x ≤ 1/10000) : expo x ≤ x^2/2 + 17*x^3/100 := by
  have h := exp_bound' hx (show x ≤ 1 by linarith) (n := 4) (by norm_num)
  norm_num [sum_range_succ] at h
  unfold expo
  linarith only [h,mul_le_mul_of_nonneg_right hx' (show 0 ≤ x^3 by positivity),
    show 0 ≤ x^3 by positivity]

lemma log_upper (hx : 0 ≤ x) : log (1+x) ≤ x-x^2/2+x^3/3 := by
  let f (t : ℝ) := t-t^2/2+t^3/3-log (1+t)
  have h (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (t^3/(1+t)) t := by
    have hh := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).sub
      (((hasDerivAt_id' t).const_add 1).log (show 1+t ≠ 0 by positivity))
    convert hh using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    rw [(h t ht').deriv]
    positivity
  have hh := hm (show (0:ℝ) ∈ Set.Ici 0 from le_rfl) (show x ∈ Set.Ici 0 from hx) hx
  rw [show f 0 = 0 by simp [f]] at hh
  exact sub_nonneg.mp hh

lemma expo_negative (hd : 0 ≤ d) (hd' : d ≤ 3) : d^2/8 ≤ expo (-d) := by
  let f (t : ℝ) := exp (-t)-1+t-t^2/8
  have h (t : ℝ) : HasDerivAt f (1-exp (-t)-t/4) t := by
    have hh := ((((hasDerivAt_id' t).neg.exp).sub_const 1).add
      (hasDerivAt_id' t)).sub ((hasDerivAt_pow 2 t).div_const 8)
    convert hh using 1
    norm_num
    ring
  have hm : MonotoneOn f (Set.Icc 0 3) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    intro t ht
    obtain ⟨ht,ht'⟩ := interior_subset ht
    have hi : exp (-t) ≤ (t+1)⁻¹ := by
      rw [exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (add_one_le_exp t)
    rw [(h t).deriv]
    have he : (t+1)⁻¹ ≤ 1-t/4 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left ht' ht]
    linarith only [he,hi]
  have hh := hm (show (0:ℝ) ∈ Set.Icc 0 3 by simp)
    (show d ∈ Set.Icc 0 3 from ⟨hd,hd'⟩) hd
  rw [show f 0 = 0 by simp [f]] at hh
  unfold f at hh
  unfold expo
  linarith only [hh]

end

end CliqueSubdivisions.Forest
