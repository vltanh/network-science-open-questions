module

public import CliqueSubdivisions.GrowthHistogram
public import CliqueSubdivisions.PivotLower
public import CliqueSubdivisions.BarePrefix

@[expose] public section

namespace CliqueSubdivisions.Bare

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Forest Pivot

variable {n : ℕ} {z y x δ η C : ℝ}

private lemma neg_exp_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  simpa only [Pi.neg_apply,mul_neg_one] using (hasDerivAt_id' x).neg.exp

private def slopeAt (x : ℝ) := (1 - (1+x)*Real.exp (-x))/(1-Real.exp (-x))^2

private lemma parameter_deriv (hx : 0 < x) :
    HasDerivAt parameter (slopeAt x) x := by
  have h := (hasDerivAt_id' x).div ((neg_exp_deriv x).const_sub 1) (denom_pos hx).ne'
  unfold slopeAt parameter
  convert h using 1
  ring

private lemma slope_lower (hx : Forest.Small x) : 1/4 ≤ slopeAt x := by
  have hh := (mean_sizes hx 1).1
  rw [meanSize,Nat.cast_one,one_mul,one_mul] at hh
  have hl : 1 - Real.exp (-x) ≤ x := by linarith only [Real.add_one_le_exp (-x)]
  have hd := denom_pos hx.pos
  rw [slopeAt,le_div_iff₀ (by positivity)]
  linarith only [hh,pow_le_pow_left₀ hd.le hl 2]

lemma parameter_gap (hx : 0 < x) (hy : Forest.Small y) (h : x < y) :
    (y-x)/4 ≤ parameter y - parameter x := by
  obtain ⟨a,ha,he⟩ := exists_hasDerivAt_eq_slope parameter slopeAt h
    (fun _ hu => (parameter_deriv (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => parameter_deriv (hx.trans hu.1))
  have hh := (slope_lower ⟨hx.trans ha.1,ha.2.le.trans hy.small⟩).trans_eq he
  linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hh]

private lemma size_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (meanSize n) (n*x*Real.exp (-x)) x := by
  have h := ((((hasDerivAt_id' x).const_add 1).mul (neg_exp_deriv x)).const_sub 1).const_mul
    (n:ℝ)
  unfold meanSize
  convert h using 1
  ring

private lemma surplus_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (meanSurplus n) (meanSize n x) x := by
  have h := (((hasDerivAt_id' x).sub_const 2).add
    (((hasDerivAt_id' x).const_add 2).mul (neg_exp_deriv x))).const_mul (n:ℝ)
  unfold meanSurplus meanSize
  convert h using 1
  ring

lemma size_upper (n : ℕ) (hx : 0 < x) : meanSize n x ≤ n*x^2 := by
  unfold meanSize
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x))
    (show 0 ≤ 1+x by positivity)]

lemma size_move (n : ℕ) (hz : 0 < z) (hx : 0 < x) (hu : x ≤ 2*z) :
    |meanSize n x - meanSize n z| ≤ n*(2*z)*|x-z| := by
  have he (u : ℝ) (hm : u ∈ Set.Ioc 0 (2*z)) :
      ‖(n:ℝ)*u*Real.exp (-u)‖ ≤ n*(2*z) := by
    have hp := hm.1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.le))).trans
      (mul_le_mul_of_nonneg_left hm.2 (by positivity))
  have h := (convex_Ioc (0:ℝ) (2*z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (size_deriv n u).hasDerivWithinAt) he
    (show z ∈ Set.Ioc 0 (2*z) from ⟨hz, by linarith only [hz]⟩) ⟨hx,hu⟩
  simpa only [Real.norm_eq_abs] using h

lemma surplus_move (n : ℕ) (hz : Forest.Small (2*z)) (hx : 0 < x) (hu : x ≤ 2*z) :
    |meanSurplus n x - meanSurplus n z| ≤ n*(2*z)^2*|x-z| := by
  have he (u : ℝ) (hm : u ∈ Set.Ioc 0 (2*z)) :
      ‖meanSize n u‖ ≤ n*(2*z)^2 := by
    have hp := hm.1
    have hl := (mean_sizes ⟨hp,hm.2.trans hz.small⟩ n).1
    rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity) hl)]
    exact (size_upper n hp).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hm.2 2) (by positivity))
  have h := (convex_Ioc (0:ℝ) (2*z)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (surplus_deriv n u).hasDerivWithinAt) he
    (show z ∈ Set.Ioc 0 (2*z) from ⟨by linarith only [hz.pos],by linarith only [hz.pos]⟩) ⟨hx,hu⟩
  simpa only [Real.norm_eq_abs] using h

end

end CliqueSubdivisions.Bare
