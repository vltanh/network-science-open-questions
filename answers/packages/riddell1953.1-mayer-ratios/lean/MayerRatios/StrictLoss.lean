module

public import MayerRatios.StrictSums
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace MayerRatios.Strict

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {u L : ℕ → ℝ} {x h : ℝ}

def deficit (u L : ℕ → ℝ) (j : ℕ) := u j - L j / (j+1:ℝ)

def saving (u L : ℕ → ℝ) :=
  deficit u L 1 / Real.exp 1^2 + deficit u L 2 / Real.exp 1^3

lemma deficit_nonneg (hl : ∀ j, L j ≤ (j+1:ℝ)*u j) (j : ℕ) : 0 ≤ deficit u L j := by
  rw [deficit,sub_nonneg,div_le_iff₀ (by positivity),mul_comm]
  exact hl j

lemma saving_formula (hr : LogRates u L) (h₀ : u 0 = 1) (h₁ : u 1 = 1) :
    saving u L = (3/2-u 2) / Real.exp 1^2 + (2*u 2-u 3-1/3) / Real.exp 1^3 := by
  have ha := hr 0
  have hb := hr 1
  have hc := hr 2
  norm_num [convolution,sum_range_succ,h₀,h₁] at ha hb hc
  rw [saving]
  refine congrArg₂ (· + ·) (congrArg (· / Real.exp 1^2) ?_)
    (congrArg (· / Real.exp 1^3) ?_)
  · norm_num [deficit,h₁]
    linarith
  norm_num [deficit]
  rw [← ha] at hc
  linarith

lemma saving_bounds (h₁ : u 1 = 1) (h₂ : 9/8 ≤ u 2) (h₂' : u 2 ≤ 3/2)
    (hr : LogRates u L) (h₀ : u 0 = 1)
    (hl : ∀ j, 0 ≤ L j ∧ L j ≤ (j+1:ℝ)*u j) (hs : L 2 < 3 * u 2) :
    0 < saving u L ∧ saving u L ≤ 1/5 := by
  have hd₁ := deficit_nonneg (fun j => (hl j).2) 1
  have hd₂ : 0 < deficit u L 2 := by
    norm_num [deficit]
    linarith
  have he : (5:ℝ)/2 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have ha : deficit u L 1 ≤ 3/8 := by
    have h := hr 1
    have h' := hr 0
    norm_num [convolution,sum_range_succ,h₀,h₁,deficit] at h h' ⊢
    linarith
  have hb : deficit u L 2 ≤ 3/2 :=
    (sub_le_self _ (div_nonneg (hl 2).1 (by positivity))).trans h₂'
  rw [saving]
  refine ⟨by positivity,?_⟩
  refine (add_le_add (div_le_div₀ (by norm_num) ha (by positivity)
    (pow_le_pow_left₀ (by norm_num) he 2)) (div_le_div₀ (by norm_num) hb (by positivity)
    (pow_le_pow_left₀ (by norm_num) he 3))).trans ?_
  norm_num

lemma small_point (hh : h ≤ 1/5) : Real.exp (h-1) ≤ 1/2 := by
  rw [show h-1 = -(1-h) by ring,Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  exact (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp
    (by linarith only [Real.log_two_lt_d9,hh])

lemma saving_le (hl : ∀ j, L j ≤ (j+1:ℝ)*u j)
    (hx : (Real.exp 1)⁻¹ ≤ x) {n : ℕ} (hn : 2 ≤ n) :
    saving u L ≤ ∑ j ∈ range (n+1), deficit u L j * x^(j+1) := by
  have hx₀ := (inv_pos.mpr (Real.exp_pos 1)).le.trans hx
  have h (j : ℕ) : deficit u L j / Real.exp 1^(j+1) ≤ deficit u L j * x^(j+1) := by
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (deficit_nonneg hl j)
  have hsub : ({1,2} : Finset ℕ) ⊆ range (n+1) := by
    rw [insert_subset_iff,singleton_subset_iff,mem_range,mem_range]
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
    mul_nonneg (deficit_nonneg hl j) (pow_nonneg hx₀ _))
  rw [sum_insert (by simp),sum_singleton]
  exact add_le_add (h 1) (h 2)

lemma difference (u L : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    x * sectionSum u x n - logPrefix L (n+1) x =
      ∑ j ∈ range (n+1), deficit u L j * x^(j+1) := by
  rw [sectionSum,logPrefix,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [deficit,pow_succ]; ring

lemma short_prefix (h₀ : u 0 = 1) (h₁ : u 1 = 1)
    (hl : ∀ j, L j ≤ (j+1:ℝ)*u j) (hx₀ : 0 ≤ x) (hx : x ≤ 1/2)
    {n : ℕ} (hn : n < 2) : logPrefix L (n+1) x ≤ 3/4 := by
  have h : 0 ≤ x * sectionSum u x n - logPrefix L (n+1) x := by
    rw [difference]
    exact sum_nonneg fun j _ => mul_nonneg (deficit_nonneg hl j) (pow_nonneg hx₀ _)
  refine (sub_nonneg.mp h).trans ?_
  interval_cases n <;> norm_num [sectionSum,sum_range_succ,h₀,h₁] <;> nlinarith

end
end MayerRatios.Strict
