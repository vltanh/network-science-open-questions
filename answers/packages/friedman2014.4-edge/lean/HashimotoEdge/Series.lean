module

public import HashimotoEdge.Defs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

private theorem shiftedSeries (u : ℝ) (h : ℕ) (hp : 0 < u) (hl : u < 1) :
    Summable (fun l : ℕ => (l+1 : ℝ)^h * u^l) := by
  have hn : ‖u‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hp]
  have hS : Summable (fun l : ℕ => ((l+1:ℕ):ℝ)^h * u^(l+1)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^h * u^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one h hn)
  refine (hS.mul_right u⁻¹).congr ?_
  intro l
  change ((l+1:ℕ):ℝ)^h * u^(l+1) * u⁻¹ = (l+1 : ℝ)^h * u^l
  rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

/-- Repeated traversals offset the exponential count of chain words. See `lem:tail`. -/
theorem geometricTail (q u : ℝ) (a p : ℕ) (hq : 0 < q) (hu : 0 < u) (ht : q*u^a < 1) :
    Summable (fun n : ℕ => (n+1:ℝ)^p * q^n * u^(a*n)) := by
  refine (shiftedSeries (q*u^a) p (by positivity) ht).congr ?_
  intro n
  rw [mul_pow, pow_mul, mul_assoc]

open scoped NNReal ENNReal in
/-- The error series defines an analytic function throughout the open disk. See `lem:error`. -/
theorem errorSeries (s : ℝ) (e : ℕ → ℂ) (C : ℝ) (p : ℕ) (hs : 0 < s) (hc : 0 ≤ C)
    (he : ∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n) :
    ∃ E : ℂ → ℂ, AnalyticOnNhd ℂ E (Metric.ball 0 (1/s)) ∧
      ∀ z ∈ Metric.ball (0:ℂ) (1/s), HasSum (fun n => e n * z^n) (E z) := by
  let P := FormalMultilinearSeries.ofScalars ℂ e
  have hball : Metric.ball (0:ℂ) (1/s) ⊆ Metric.eball 0 P.radius := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    obtain ⟨t, ht, h₁⟩ := exists_between hz
    have ht' := lt_of_le_of_lt (norm_nonneg z) ht
    let r : ℝ≥0 := ⟨t,ht'.le⟩
    have h₂ : s*t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hs).mp h₁
    let c : ℝ≥0 := ⟨C,hc⟩
    have hS := (shiftedSeries (s*t) p (by positivity) h₂).mul_left (c:ℝ)
    have hl : (r:ℝ≥0∞) ≤ P.radius := by
      apply P.le_radius_of_summable
      refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hS
      intro n
      change ‖FormalMultilinearSeries.ofScalars ℂ e n‖ * t^n ≤ C * ((n+1:ℝ)^p * (s*t)^n)
      rw [FormalMultilinearSeries.ofScalars_norm, mul_pow, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (he n) (by positivity)
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r from ht)) hl
  refine ⟨P.sum, FormalMultilinearSeries.analyticOnNhd.mono hball, ?_⟩
  intro z hz
  refine (P.hasSum (hball hz)).congr_fun fun n => ?_
  unfold P
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- A rising binomial progression has a rational generating function. See `lem:term`. -/
theorem termSeries (a b z : ℂ) (h : ℕ) (hz : ‖b*z‖ < 1) :
    HasSum (fun n => term a b h n * z^n) (a / (1-b*z)^(h+1)) := by
  have hS := (hasSum_choose_mul_geometric_of_norm_lt_one h hz).mul_left a
  rw [mul_one_div] at hS
  refine hS.congr_fun fun n => ?_
  simp only [term, mul_pow]
  ring

end HashimotoEdge
