module

public import SparseColours.ProfileDefs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-! Derivative bounds of order (C√k)^k yield entire extensions. -/

@[expose] public section
open Filter Topology Set FormalMultilinearSeries
noncomputable section

namespace SparseColours.Profiles

open Real (sqrt exp)

variable {C r : ℝ} {F : ℝ → ℝ}

private lemma majorant (hC : 0 < C) (hr : 0 ≤ r) :
    ∀ᶠ k : ℕ in atTop, (C * sqrt k)^k / k.factorial * r^k ≤ (1/2:ℝ)^k := by
  have hz := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop
    (C * r * exp 1)
  filter_upwards [hz.eventually_lt_const (by norm_num : (0:ℝ) < 1/2), eventually_ge_atTop 1]
    with k hk hn
  have hp : 0 < sqrt k := by positivity
  have h₁ : (C*r/sqrt k) * k = C*sqrt k*r := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne']
    linear_combination -(C*r) * Real.sq_sqrt (Nat.cast_nonneg k)
  have h₂ : (k:ℝ)^k / k.factorial ≤ (exp 1)^k := by
    simpa only [← Real.exp_natCast_mul, mul_one] using
      Real.pow_div_factorial_le_exp k (Nat.cast_nonneg k) k
  calc
    _ = (C*r/sqrt k)^k * ((k:ℝ)^k / k.factorial) := by
      rw [div_mul_eq_mul_div, ← mul_pow, ← mul_div_assoc, ← mul_pow, h₁]
    _ ≤ (C*r/sqrt k)^k * (exp 1)^k := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := by
      rw [← mul_pow, div_mul_eq_mul_div]
      change C*r*exp 1/sqrt k < _ at hk
      exact pow_le_pow_left₀ (by positivity) hk.le k

private lemma infinite_radius {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a : ℕ → 𝕜)
    (hC : 0 < C) (ha : ∀ k, ‖a k‖ ≤ (C * sqrt k)^k / k.factorial) :
    (ofScalars 𝕜 a).radius = ⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  refine Summable.of_norm_bounded_eventually
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [majorant hC r.coe_nonneg] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ofScalars_norm]
  exact (mul_le_mul_of_nonneg_right (ha k) (by positivity)).trans hk

private def coefficient (F : ℝ → ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k F 0 / k.factorial

private lemma taylor_sum (hd : ∀ k : ℕ, ContDiff ℝ k F) {x : ℝ} (hx : 0 ≠ x) (n : ℕ) :
    taylorWithinEval F n (uIcc 0 x) 0 x =
      ∑ k ∈ Finset.range (n+1), coefficient F k * x^k := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    (hd k).contDiffAt left_mem_uIcc, smul_eq_mul, sub_zero, coefficient]
  ring

private lemma taylor_convergence (hC : 0 < C) (hd : ∀ k : ℕ, ContDiff ℝ k F)
    (hb : ∀ k x, |iteratedDeriv k F x| ≤ (C * sqrt k)^k) {x : ℝ} (hx : 0 ≠ x) :
    Tendsto (fun n => ∑ k ∈ Finset.range (n+1), coefficient F k * x^k)
      atTop (𝓝 (F x)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hn := tendsto_add_atTop_nat 1
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (ht.comp hn)
  filter_upwards [hn.eventually (majorant hC (abs_nonneg x))] with n hg
  have hc : ContDiff ℝ (n+1) F := by simpa using hd (n+1)
  obtain ⟨y,_,hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=n) hx hc.contDiffOn
  rw [dist_comm, Real.dist_eq, ← taylor_sum hd hx, hy, abs_div, abs_mul, abs_pow,
    Nat.abs_cast, sub_zero, ← div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hb _ y) (by positivity))
    (by positivity)).trans hg

private lemma real_sum (hC : 0 < C) (hd : ∀ k : ℕ, ContDiff ℝ k F)
    (hb : ∀ k x, |iteratedDeriv k F x| ≤ (C * sqrt k)^k)
    (hr : (ofScalars ℝ (coefficient F)).radius = ⊤) :
    ofScalarsSum (coefficient F) = F := by
  ext x
  by_cases hx : 0 = x
  · subst x
    simp [ofScalarsSum_zero, coefficient]
  have he : x ∈ Metric.eball 0 (ofScalars ℝ (coefficient F)).radius := by
    rw [hr, Metric.eball_top]
    exact mem_univ _
  have hs := ((ofScalars ℝ (coefficient F)).hasSum he).tendsto_sum_nat
  simp only [ofScalars_apply_eq, smul_eq_mul] at hs
  exact tendsto_nhds_unique (hs.comp (tendsto_add_atTop_nat 1))
    (taylor_convergence hC hd hb hx)

lemma entire (hC : 0 < C) (hd : ∀ k, Differentiable ℝ (iteratedDeriv k F))
    (hb : ∀ k x, |iteratedDeriv k F x| ≤ (C * sqrt k)^k) :
    AnalyticOnNhd ℝ F univ ∧
      ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G univ ∧ ∀ x : ℝ, G x = (F x : ℂ) := by
  have hc : ∀ k : ℕ, ContDiff ℝ k F := by
    intro k
    exact contDiff_of_differentiable_iteratedDeriv (n:=k) fun m _ => hd m
  have ha (k : ℕ) : ‖coefficient F k‖ ≤ (C * sqrt k)^k / k.factorial := by
    rw [Real.norm_eq_abs, coefficient, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (hb _ _) (by positivity)
  have hr := infinite_radius (coefficient F) hC ha
  have hs := real_sum hC hc hb hr
  let a (k : ℕ) : ℂ := coefficient F k
  have hz := infinite_radius a hC fun k => by simpa [a, Complex.norm_real] using ha k
  refine ⟨?_, ofScalarsSum a, ?_, ?_⟩
  · rw [← hs, ← Metric.eball_top (0:ℝ), ← hr]
    exact FormalMultilinearSeries.analyticOnNhd
  · rw [← Metric.eball_top (0:ℂ), ← hz]
    exact FormalMultilinearSeries.analyticOnNhd
  · intro x
    rw [← hs, ofScalars_sum_eq, ofScalars_sum_eq, Complex.ofReal_tsum]
    simp [a]

end SparseColours.Profiles
