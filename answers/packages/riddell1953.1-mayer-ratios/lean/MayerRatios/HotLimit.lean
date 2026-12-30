module

public import MayerRatios.Contact
public import MayerRatios.Thermodynamics

@[expose] public section

namespace MayerRatios.HotLimit

open Filter Topology Packing
open scoped Classical
noncomputable section

lemma scale_growth : Tendsto scale atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (show 0 < (1/10:ℝ) by norm_num))

lemma scale_reach (T : ℝ) : ∀ᶠ j in atTop, ∃ t ≥ T, scale t = j := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    eventually_ge_atTop 1] with j hj hj1
  have ha : 1 ≤ (j:ℝ) := by exact_mod_cast hj1
  refine ⟨(j:ℝ)^10, hj.trans (le_self_pow₀ ha (by decide)), ?_⟩
  rw [scale, show (1/10:ℝ) = ((10:ℕ):ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg j) (by decide), Nat.floor_natCast]

lemma scale_lower {t : ℝ} (ht : 0 ≤ t) : (scale t:ℝ)^10 ≤ t := by
  have h : (scale t:ℝ) ≤ t ^ (1/10:ℝ) := Nat.floor_le (by positivity)
  apply (pow_le_pow_left₀ (by positivity) h 10).trans
  rw [← Real.rpow_mul_natCast ht]
  norm_num

lemma scale_logs {t : ℝ} (ht : 0 < t) (hk : 2 ≤ scale t) :
    Real.log (scale t) ≤ Real.log t ∧ Real.log t ≤ 20 * Real.log (scale t) := by
  have h2 : 2 ≤ (scale t:ℝ) := by exact_mod_cast hk
  have h1 : 1 ≤ (scale t:ℝ) := by linarith
  have hu : t ^ (1/10:ℝ) < (scale t:ℝ) + 1 := Nat.lt_floor_add_one _
  have hv : t ^ (1/10:ℝ) ≤ (scale t:ℝ)^2 := by nlinarith
  have he := Real.log_le_log (by positivity) hv
  rw [Real.log_rpow ht, Real.log_pow] at he
  norm_num at he
  exact ⟨Real.log_le_log (by linarith) ((le_self_pow₀ h1 (by decide)).trans
    (scale_lower ht.le)), by linarith⟩

lemma scaled_error {t C : ℝ} (hC : 0 < C) (ht : 0 < t) (hk : 2 ≤ scale t)
    (hl : 1 ≤ Real.log t) :
    C * Real.log (scale t) / scale t ≤ C * (Real.log t)^2 / scale t ∧
    C * (Real.log t)^2 / scale t ≤ (400*C) * (Real.log (scale t))^2 / scale t ∧
    C * (Real.log t)^2 / scale t ≤ 2*C * slopeError t^2 := by
  obtain ⟨ha,hb⟩ := scale_logs ht hk
  have hk1 : 1 ≤ (scale t:ℝ) := by exact_mod_cast (show 1 ≤ scale t by omega)
  have hk0 : 0 < (scale t:ℝ) := by linarith
  refine ⟨?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha.trans (le_self_pow₀ hl (by decide))) hC.le) hk0.le
  · apply div_le_div_of_nonneg_right _ hk0.le
    have a := pow_le_pow_left₀ (show 0 ≤ Real.log t by linarith) hb 2
    linarith only [mul_le_mul_of_nonneg_left a hC.le]
  · have hu : t ^ (1/10:ℝ) < (scale t:ℝ) + 1 := Nat.lt_floor_add_one _
    have he : t ^ (1/10:ℝ) ≤ 2 * (scale t:ℝ) := by linarith
    rw [slopeError, div_pow, ← Real.rpow_mul_natCast ht.le,
      show (1/20:ℝ) * ((2:ℕ):ℝ) = 1/10 by norm_num, ← mul_div_assoc,
      div_le_div_iff₀ hk0 (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left he
      (mul_nonneg hC.le (sq_nonneg (Real.log t)))]

lemma log_error_decay (C : ℝ) (n : ℕ) :
    Tendsto (fun j : ℕ => C * (Real.log j)^n / j) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, mul_div_assoc] using h.const_mul C

end
end MayerRatios.HotLimit

namespace MayerRatios
open Filter Topology HotLimit
open Packing

/-- The thermodynamic conclusion from the packing and contact volume inequalities. -/
theorem highPressure {C : ℝ} (hC : 0 < C) {K : ℕ}
    (packing : ∀ k ≥ K, ∀ t : ℝ, (k:ℝ)^10 ≤ t →
      gain k - C*Real.log k/k ≤ excess t)
    (covering : ∀ᶠ t in atTop, excess t ≤ gain (scale t) +
      C * (Real.log t)^2 / scale t)
    (comparison : ∀ k ≥ K, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
      gain j ≤ gain k + C*Real.log k/k + δ) :
    ∃ γ : ℝ, Tendsto gain atTop (𝓝 γ) ∧ Tendsto excess atTop (𝓝 γ) ∧
      (∀ᶠ k in atTop, |gain k - γ| ≤ C*Real.log k/k) ∧
      ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2 := by
  have hs : ∀ᶠ t in atTop, (0 < t) ∧ 2 ≤ scale t ∧ 1 ≤ Real.log t ∧ K ≤ scale t :=
    (eventually_gt_atTop 0).and ((scale_growth.eventually (eventually_ge_atTop 2)).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)).and
        (scale_growth.eventually (eventually_ge_atTop K))))
  have hc : ∀ᶠ t in atTop, |excess t - gain (scale t)| ≤ C * (Real.log t)^2 / scale t := by
    filter_upwards [hs,covering] with t ht hu
    obtain ⟨ht,hk,hl,hK⟩ := ht
    have ha := (scaled_error hC ht hk hl).1
    rw [abs_le]
    constructor
    · linarith only [ha, packing _ hK t (scale_lower ht.le)]
    · linarith only [hu]
  have he : Tendsto (fun k : ℕ => C * Real.log k / k) atTop (𝓝 0) := by
    simpa using log_error_decay C 1
  obtain ⟨γ,hg,hp,her,_⟩ := pressure_limit (g := gain) (Q := excess) he
    (log_error_decay (400*C) 2) scale_growth scale_reach (by
      filter_upwards [hs,hc] with t ht hu
      exact hu.trans (scaled_error hC ht.1 ht.2.1 ht.2.2.1).2.1)
    (fun k hk => (eventually_ge_atTop ((k:ℝ)^10)).mono (packing k hk)) comparison
  refine ⟨γ, hg, hp, (eventually_ge_atTop K).mono her, 4*C, by positivity, ?_⟩
  filter_upwards [hs,hc] with t ht hu
  obtain ⟨ht,hk,hl,hK⟩ := ht
  obtain ⟨ha,_,hb⟩ := scaled_error hC ht hk hl
  linarith only [abs_sub_le (excess t) (gain (scale t)) γ, hu, her _ hK, ha, hb]

end MayerRatios
