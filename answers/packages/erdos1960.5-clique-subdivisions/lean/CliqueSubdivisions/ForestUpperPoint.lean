module

public import CliqueSubdivisions.ForestTight

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Forest

open Real

variable {n m : ℕ} {w z x : ℝ}

private lemma away_action (hz : Small z) (hx : 49*z/100 ≤ x) (hx' : x ≤ 3)
    (hr : ¬ Central z x) :
    action (parameter z) x (rootMean z x) 0 ≤ -(z*x^2/25600) := by
  have hx₀ : 0 ≤ x := by linarith only [hx, hz.pos]
  have h : x^2 ≤ 25*(x-z)^2 := by
    by_cases h : 3*z/4 ≤ x
    · have ht : 5*z/4 < x := lt_of_not_ge fun he => hr ⟨h,he⟩
      linarith only [pow_le_pow_left₀ hx₀ (show x ≤ 5*(x-z) by linarith only [ht]) 2]
    · linarith only [pow_le_pow_left₀ hx₀ (show x ≤ 5*(z-x) by linarith only [h,hz.pos]) 2]
  linarith only [action_near hz hx hx', mul_le_mul_of_nonneg_left h hz.pos.le]

private lemma far_action (hz : Small z) (hx : 49*z/100 ≤ x) (hx' : 1/10 ≤ x)
    (hr : ¬ Central z x) :
    ∃ y, 0 < y ∧ y ≤ 1 ∧ action (parameter z) x y 0 ≤ -(z/2560000) := by
  by_cases ht : x ≤ 3
  · refine ⟨rootMean z x, root_pos hz x, root_upper hz hx, ?_⟩
    linarith only [away_action hz hx ht hr,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx' 2) hz.pos.le]
  have hy := mul_pos (parameter_pos hz.pos) (exp_pos (-x))
  refine ⟨parameter z * exp (-x), hy, ?_, ?_⟩
  · rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith only [add_one_le_exp x, hz.two, ht]
  · rw [action_identity hz, sub_self, zero_add, show expo 0 = 0 by simp [expo],
      mul_zero, zero_sub]
    have hl : 1 ≤ defect z x := by
      unfold defect
      linarith only [ht, hz.two, hy]
    linarith only [pow_le_pow_left₀ (by norm_num) hl 2, hz.small]

private lemma far_strip (hz : Small z) (hn : 0 < n) (hw : 0 < w) (hc : parameter z = n*w)
    (hx : 49*z/100 ≤ x) (hx' : 1/10 ≤ x) (hr : ¬ Central z x) (hxx : x^2 = 2*m*w) :
    strip n m w 0 ≤ 18*exp 3*√n * exp (-(n*z/5120000)) := by
  obtain ⟨y, hy, hy', ha⟩ := far_action hz hx hx' hr
  refine (strip_crude hw (by linarith only [hx']) hxx hy hy' hn hc hz.two).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ((div_le_iff₀ hw).mpr ?_)) (by positivity)
  have hb : (n:ℝ)*w ≤ 2 := hc.symm.trans_le hz.two
  linarith only [ha, mul_le_mul_of_nonneg_right hb hz.pos.le]


private lemma short_strip (hz : Small z) (hn : 0 < n) (hw : 0 < w) (hc : parameter z = n*w)
    (hg : 64 ≤ n*z^3) (hx : 49*z/100 ≤ x) (hx' : x ≤ 1/10)
    (hr : ¬ Central z x) (hxx : x^2 = 2*m*w) :
    strip n m w 0 ≤ 2*(2415919104*exp 3) / √(n*z) * exp (-(m:ℝ)/(12800/z)) := by
  have hz₀ := hz.pos
  have hx₀ : 0 < x := by linarith only [hx,hz₀]
  have hxz : z/4 ≤ x := by linarith only [hx,hz₀]
  have hg' : 1 ≤ n*x^3 := by
    linarith only [hg, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hxz 3)
      (Nat.cast_nonneg n)]
  have hd : 1 - rootMean z x ≤ 2*x := by
    have hl : 1-center z x ≤ rootMean z x :=
      (one_sub_le_exp_neg _).trans (le_mul_of_one_le_left (exp_pos _).le hz.one)
    unfold center at hl
    linarith only [hl,hxz,hx₀]
  have hy : 1/2 ≤ rootMean z x := by linarith only [hd,hx']
  have he : action (parameter z) x (rootMean z x) 0 / w ≤ -(m:ℝ)/(12800/z) := by
    have ha := away_action hz hx (by linarith only [hx']) hr
    rw [hxx] at ha
    rw [div_le_iff₀ hw, div_div_eq_mul_div]
    linarith only [ha]
  have hs : √(n*z) ≤ 2*√(n*x) := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hxz (Nat.cast_nonneg n)]
  refine (strip_local hn hx₀ hg' hw hc hz.two (by linarith only [hx₀]) hxx hy
    (root_upper hz hx) hd 0).trans ?_
  rw [← div_mul_eq_mul_div]
  apply mul_le_mul _ (exp_le_exp.mpr he) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2415919104 * exp 3)]

/-- A geometric bound in the strip index plus an exponentially small remainder. -/
lemma upper_strip (hz : Small z) (hn : 0 < n) (hw : 0 < w) (hc : parameter z = n*w)
    (hg : 64 ≤ n*z^3) (hx : 49*z/100 ≤ radius w m) (hr : ¬ Central z (radius w m)) :
    strip n m w 0 ≤ 2*(2415919104*exp 3) / √(n*z) * exp (-(m:ℝ)/(12800/z)) +
      18*exp 3*√n * exp (-(n*z/5120000)) := by
  rcases le_total (radius w m) (1/10) with hs | hl
  · exact (short_strip hz hn hw hc hg hx hs hr (radius_sq hw m)).trans
      (le_add_of_nonneg_right (by positivity))
  · exact (far_strip hz hn hw hc hx hl hr (radius_sq hw m)).trans
      (le_add_of_nonneg_left (by positivity))

end CliqueSubdivisions.Forest
