module

public import MayerRatios.GhostSum
public import MayerRatios.GhostSector

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Ghost

lemma Profile.noRestriction {d : ℕ} : Gate (fun _ : Space d => (1:ℝ)) :=
  ⟨measurable_const,fun _ => zero_le_one,fun _ => le_rfl⟩

theorem Ghost.siteMixture {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ} (hf : Repulsive f)
    (hv : Gate g) :
    let t := 65536 * Real.exp (-(1/65536)) * (growth f)⁻¹
    ∃ a : ℕ × ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, i.1 + 1 < i.2 → a i = 0) ∧
      (∀ n, HasSum (term t a n) ((growth f)⁻¹ ^ n * Profile.coefficient f g n)) ∧
      ∀ n, rare t (1/16384) a n ≤ 4 * Real.exp (-(1/524288))^n := by
  intro t
  have hg : 0 < growth f := Real.exp_pos _
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨F⟩ := family_exists hf hv
  refine ⟨pooled (F.coeff t),fun i => tsum_nonneg (fun N => F.coeff_pos ht N i),?_,?_,
    F.estimate hd hf hv⟩
  · intro i hi
    unfold pooled
    exact (tsum_congr (fun N => F.coeff_zero t N i (Or.inr hi))).trans tsum_zero
  · intro n
    exact (transpose ht (F.coeff_pos ht) (F.finite t) (F.exact_sum hf hv _) (1/16384) n).1

/-- Positive binomial expansion of the rooted coefficients at their growth scale. -/
theorem leafMixture {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let t := 65536 * Real.exp (-(1/65536)) * (growth f)⁻¹
    ∃ a : ℕ × ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, i.1 + 1 < i.2 → a i = 0) ∧
      (∀ n, HasSum (term t a n) ((growth f)⁻¹ ^ n * rooted f n)) ∧
      ∀ n, rare t (1/16384) a n ≤ 4 * Real.exp (-(1/524288))^n := by
  simpa only [Profile.coefficient_one] using siteMixture hd hf Profile.noRestriction

lemma Ghost.activity_bounds {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    1 ≤ activity (growth f)⁻¹ ∧ activity (growth f)⁻¹ ≤ 65536 := by
  have hg : 0 < growth f := Real.exp_pos _
  obtain ⟨hl,hu,_⟩ := growthBounds hd hf
  have h : Real.exp 1 ≤ 4 := by
    have h₁ : Real.exp (1/2) ≤ 2 := by
      exact (Real.exp_bound_div_one_sub_of_interval (x := 1/2)
        (by norm_num) (by norm_num)).trans (by norm_num)
    rw [show (1:ℝ) = 1/2 + 1/2 by norm_num,Real.exp_add]
    exact (mul_self_le_mul_self (Real.exp_pos _).le h₁).trans (by norm_num)
  have hp := Real.exp_pos (-(1/65536))
  unfold activity
  constructor
  · rw [←div_eq_mul_inv,le_div_iff₀ hg,one_mul]
    exact (hu.trans h).trans (by linarith only [Real.add_one_le_exp (-(1/65536))])
  apply le_trans (mul_le_of_le_one_right (by positivity)
    (inv_le_one_of_one_le₀ ((Real.one_le_sqrt.mpr (by norm_num)).trans hl)))
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by norm_num))

theorem Ghost.siteContinuation {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ} (hf : Repulsive f)
    (hv : Gate g) :
    ∃ F : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun n => (((growth f)⁻¹ ^ n * Profile.coefficient f g n : ℝ) : ℂ) * z^n) (F z)) ∧
      ∀ z : ℂ, ‖z‖ < 1 + (1-z.re/‖z‖)/2^35 → DifferentiableAt ℂ F z := by
  obtain ⟨a,ha,_,hs,hr⟩ := Ghost.siteMixture hd hf hv
  obtain ⟨ht,hu⟩ := activity_bounds hd hf
  have hp := zero_lt_one.trans_le ht
  obtain ⟨F,hF,h₁,h₂⟩ := binomialContinuation hp (by norm_num : (0:ℝ) < 1/16384)
    (by norm_num : (0:ℝ) ≤ 4) (Real.exp_pos (-(1/524288)))
    (Real.exp_lt_one_iff.mpr (by norm_num)) ha hs (fun n => site_cap hd hf hv n) hr
  refine ⟨F,hF,fun z hz => ?_⟩
  rcases lt_or_ge ‖z‖ 1 with h|h
  · exact h₁ z h.le (fun he => by rw [he,norm_one] at h; exact lt_irrefl _ h)
  exact h₂ z (sector ht hu h hz).1 (sector ht hu h hz).2

/-- The rooted series extends across its circle except at positive normalized argument one. -/
theorem angularContinuation {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ F : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < 1 →
        HasSum (fun n => (((growth f)⁻¹ ^ n * rooted f n : ℝ) : ℂ) * z^n) (F z)) ∧
      ∀ z : ℂ, ‖z‖ < 1 + (1-z.re/‖z‖)/2^35 → DifferentiableAt ℂ F z := by
  simpa only [Profile.coefficient_one] using siteContinuation hd hf Profile.noRestriction

end
end MayerRatios
