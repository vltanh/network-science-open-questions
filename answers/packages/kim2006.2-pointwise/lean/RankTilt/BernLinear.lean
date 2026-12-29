module

public import RankTilt.Bernoulli

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type} [DecidableEq V] {p : ℝ}

theorem bern_product (p : ℝ) (I : Finset V) (h : V → ℝ → ℝ) :
    bern p I (fun S => ∏ i ∈ I, h i (bit p S i)) =
      ∏ i ∈ I, (p*h i (1-p)+(1-p)*h i (-p)) := by
  rw [prod_add]
  refine sum_congr rfl fun S hS => ?_
  have hs := mem_powerset.mp hS
  have h₁ : (∏ i ∈ S, h i (bit p S i)) = ∏ i ∈ S, h i (1-p) :=
    prod_congr rfl (fun i hi => by simp [bit,hi])
  have h₂ : (∏ i ∈ I \ S, h i (bit p S i)) = ∏ i ∈ I \ S, h i (-p) :=
    prod_congr rfl (fun i hi => by simp [bit,(mem_sdiff.mp hi).2])
  have h₃ := prod_union (f:=fun i => h i (bit p S i)) (disjoint_sdiff (s:=S) (t:=I))
  rw [union_sdiff_of_subset hs,h₁,h₂] at h₃
  dsimp only
  rw [h₃,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,card_sdiff_of_subset hs]
  ring

private theorem exp_small {z : ℝ} (hz : |z| ≤ 1) :
    Real.exp z ≤ 1+z+z^2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x:=z) (by rwa [Real.norm_eq_abs])
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at h
  linarith [(le_abs_self _).trans h]

private theorem bit_moment {a p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (ha : |a| ≤ 1) :
    p*Real.exp (a*(1-p))+(1-p)*Real.exp (a*(-p)) ≤ Real.exp (2*p*a^2) := by
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  have h₁ := exp_small (z:=a*(1-p)) (by
    rw [abs_mul,abs_of_nonneg hp₁]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ha)
  have h₂ := exp_small (z:=a*(-p)) (by
    rw [abs_mul,abs_neg,abs_of_nonneg hp₀]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp.2).trans ha)
  have h₃ := Real.add_one_le_exp (2*p*a^2)
  nlinarith only [h₃,mul_le_mul_of_nonneg_left h₁ hp₀,mul_le_mul_of_nonneg_left h₂ hp₁,
    mul_nonneg hp₀ (sq_nonneg a),sq_nonneg (a*p)]

/-- Exponential moment of a linear form of independent centred Bernoulli coordinates. -/
theorem bernLinear {V : Type} [DecidableEq V] {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (I : Finset V) (a : V → ℝ) (ha : ∀ i ∈ I, |a i| ≤ 1) :
    bern p I (fun S => Real.exp (∑ i ∈ I, a i * bit p S i)) ≤
      Real.exp (2*p * ∑ i ∈ I, a i^2) := by
  simp only [Real.exp_sum]
  rw [bern_product p I (fun i z => Real.exp (a i * z)),mul_sum,Real.exp_sum]
  exact prod_le_prod₀ (fun i _ => by
    have hp₀ := hp.1
    have hp₁ := sub_nonneg.mpr hp.2
    positivity) fun i hi => bit_moment hp (ha i hi)

private theorem exp_unit {a z : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : |z| ≤ 1) :
    Real.exp (a*z^2) ≤ 1 + 2*a*z^2 := by
  have h₁ : a*z^2 ≤ 1 := by
    rw [←sq_abs]
    exact (mul_le_of_le_one_left (by positivity) ha').trans (pow_le_one₀ (abs_nonneg _) hz)
  have h₂ : 0 ≤ a*z^2 := by positivity
  have h₃ := exp_small (z:=a*z^2) (by rw [abs_of_nonneg h₂]; exact h₁)
  nlinarith only [h₃,mul_le_of_le_one_left h₂ h₁]

theorem bern_square (hp : p ∈ Set.Icc (0:ℝ) 1)
    (I : Finset V) (a : V → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ 1) :
    bern p I (fun S => Real.exp (∑ i ∈ I, a i * bit p S i ^ 2)) ≤
      Real.exp (2*p * ∑ i ∈ I, a i) := by
  have hp₀ := hp.1
  have hp₁ := sub_nonneg.mpr hp.2
  simp only [Real.exp_sum]
  rw [bern_product p I (fun i z => Real.exp (a i * z^2)),mul_sum,Real.exp_sum]
  apply prod_le_prod₀ (fun i _ => by positivity)
  intro i hi
  obtain ⟨ha,ha'⟩ := ha i hi
  have h₁ := exp_unit ha ha' (z:=1-p) (by rw [abs_of_nonneg hp₁]; linarith)
  have h₂ := exp_unit ha ha' (z:=-p) (by rw [abs_neg,abs_of_nonneg hp₀]; exact hp.2)
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hp₀,mul_le_mul_of_nonneg_left h₂ hp₁,
    Real.add_one_le_exp (2*p*a i),mul_nonneg ha (sq_nonneg p)]

end RankTilt
