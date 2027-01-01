module

public import CliqueSubdivisions.SimplicityGraph

@[expose] public section

namespace CliqueSubdivisions.Simplicity

open Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {n s u : ℕ} {z η : ℝ}

private lemma low_terms (hz : 0 < z) :
    (1+z+z^2/2)*Real.exp (-z) ≤ 1 := by
  have h := Real.sum_le_exp_of_nonneg hz.le 3
  norm_num [sum_range_succ] at h
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
  exact h

private lemma size_lower (n : ℕ) (hz : 0 < z) (hz' : z ≤ 1/32) :
    n*z^2/4 ≤ meanSize n z := by
  have he : 1/2 ≤ Real.exp (-z) := by linarith only [Real.add_one_le_exp (-z), hz']
  have h : z^2/4 ≤ 1 - (1+z) * Real.exp (-z) := by
    linarith only [low_terms hz, mul_le_mul_of_nonneg_left he (sq_nonneg z)]
  unfold meanSize
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

private lemma surplus_upper (n : ℕ) (hz : 0 < z) (hz' : z ≤ 1/32) :
    meanSurplus n z ≤ n*z^3/2 := by
  have he : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h : z-2 + (2+z)*Real.exp (-z) ≤ z^3/2 := by
    linarith only [mul_le_mul_of_nonneg_left (low_terms hz)
      (show 0 ≤ 2-z by linarith only [hz']),
      mul_le_mul_of_nonneg_left he (show 0 ≤ z^3 by positivity)]
  unfold meanSurplus
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)]

lemma profile_cost (hz : 0 < z) (hz' : z ≤ 1/32) (hl : 256 ≤ n * z^3)
    (hη : η ≤ 1/8) (hp : nearProfile s u n z η) :
    simplicityCost s u ≤ 32768 * z := by
  obtain ⟨_, _, _, hs, hu⟩ := hp
  have h₁ : n*z^2/8 ≤ (s:ℝ) := by
    linarith only [size_lower n hz hz', (abs_le.mp hs).1,
      mul_le_mul_of_nonneg_right hη (show 0 ≤ n*z^2 by positivity)]
  have h₂ : (u:ℝ) ≤ n*z^3 := by
    linarith only [surplus_upper n hz hz', (abs_le.mp hu).2,
      mul_le_mul_of_nonneg_right hη (show 0 ≤ n*z^3 by positivity),
      show 0 ≤ n*z^3 by positivity]
  have hs' : (32:ℝ) ≤ s := by
    have h : n*z^3 ≤ n*z^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.le (by linarith only [hz']) (by omega)) (by positivity)
    linarith only [hl,h,h₁]
  have h₃ : (u:ℝ) ≤ 8*z*s := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hz.le]
  have hu' : 2*(u:ℝ) ≤ s := by
    linarith only [h₃,mul_le_mul_of_nonneg_right hz' (Nat.cast_nonneg s),hs']
  rw [simplicityCost,ite_eq_left (show 32 ≤ s ∧ 2*u ≤ s from
    ⟨by exact_mod_cast hs',by exact_mod_cast hu'⟩)]
  refine (min_le_right _ _).trans ?_
  rw [div_le_iff₀ (show 0 < (s:ℝ) by linarith only [hs'])]
  linarith only [h₃]

lemma cost_unit (s u : ℕ) : simplicityCost s u ≤ 1 := by
  unfold simplicityCost
  split
  · exact min_le_left _ _
  exact le_rfl

lemma near_bound (w : EdgeSet n → ℝ) (hw : ∀ S, 0 ≤ w S) (hw₁ : ∑ S, w S = 1)
    (hz : 0 < z) (hz' : z ≤ 1/32) (hl : 256 ≤ n * z^3) (hη : η ≤ 1/8) :
    (∑ S, w S * simplicityCost (coreSize S) (coreSurplus S)) ≤
      32768 * z + prob w (fun S => ¬ nearProfile (coreSize S) (coreSurplus S) n z η) := by
  unfold prob
  rw [show 32768 * z = ∑ S, w S * (32768 * z) by rw [← sum_mul,hw₁,one_mul], ← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases hp : nearProfile (coreSize S) (coreSurplus S) n z η
  · rw [ite_eq_right (not_not.mpr hp), add_zero]
    exact mul_le_mul_of_nonneg_left (profile_cost hz hz' hl hη hp) (hw S)
  rw [ite_eq_left hp]
  refine le_add_of_nonneg_of_le (mul_nonneg (hw S) (by positivity)) ?_
  exact mul_le_of_le_one_right (hw S) (cost_unit _ _)

end

end CliqueSubdivisions.Simplicity
