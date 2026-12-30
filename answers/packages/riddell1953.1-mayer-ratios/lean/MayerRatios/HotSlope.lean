module

public import MayerRatios.Contact
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace MayerRatios

open Filter Topology Packing
open scoped Classical
noncomputable section

private lemma neighboring_error {s t : ℝ} (ht : 2 ≤ t) (h₁ : t/2 ≤ s) (h₂ : s ≤ 2*t) :
    0 ≤ slopeError s ∧ slopeError s ≤ 4*slopeError t := by
  have hs : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  have ht₀ : 0 < t := by linarith
  have hl : Real.log s ≤ 2 * Real.log t := by
    have b := Real.log_le_log hs₀ (show s ≤ t^2 by nlinarith)
    rw [Real.log_pow,Nat.cast_ofNat] at b
    exact b
  have hp : t ^ (1/20:ℝ) ≤ 2 * s ^ (1/20:ℝ) := by
    apply le_trans (Real.rpow_le_rpow ht₀.le (show t ≤ 2*s by linarith) (by norm_num))
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hs₀.le]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  unfold slopeError
  refine ⟨div_nonneg (Real.log_nonneg hs) (by positivity),?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hlog := Real.log_nonneg (show 1 ≤ t by linarith)
  linarith only [mul_le_mul_of_nonneg_right hl (Real.rpow_pos_of_pos ht₀ (1/20:ℝ)).le,
    mul_le_mul_of_nonneg_left hp hlog]

private lemma log_secant {h : ℝ} (hh : -(1/2:ℝ) ≤ h) :
    h - 2*h^2 ≤ Real.log (1+h) := by
  have hp : 0 < 1+h := by linarith
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at b
  have c : (1+h)⁻¹ ≤ 1-h+2*h^2 := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    linarith only [mul_nonneg (sq_nonneg h) (show 0 ≤ 1+2*h by linarith)]
  linarith

/-- A single supporting line controls both signs of the relative step. -/
private lemma supported_secant {t h ρ : ℝ} (ht : 0 < t) (hh : -(1/2:ℝ) ≤ h)
    (line : supportsLine (physicalPressure hardCore) t ρ) :
    -6*h^2 + excess t - excess (t*(1+h)) ≤ h*(t*(1-ρ/closeDensity)-3) := by
  have hc : 0 < closeDensity := by unfold closeDensity; positivity
  have hl := div_le_div_of_nonneg_right (line (t*(1+h))) hc.le
  rw [add_div,mul_div_assoc] at hl
  unfold excess
  rw [Real.log_mul ht.ne' (show 1+h ≠ 0 by linarith)]
  linarith only [hl,log_secant hh]

/-- A uniform estimate over all supporting slopes, including corners. -/
theorem densityRate {A γ : ℝ} (hA : 0 < A)
    (hp : ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, ∀ ρ, supportsLine (physicalPressure hardCore) t ρ →
      |t * (1 - ρ / closeDensity) - 3| ≤ B * slopeError t := by
  refine ⟨6+17*A,by positivity,?_⟩
  obtain ⟨T,hT⟩ := eventually_atTop.mp hp
  have hlim : Tendsto slopeError atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (1:ℝ)/20) (by norm_num)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (2:ℝ), eventually_ge_atTop (2*T),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht htT hsmall
  intro ρ line
  let η := slopeError t
  have ht₀ : 0 < t := by linarith
  have hη : 0 < η := div_pos (Real.log_pos (show 1 < t by linarith)) (by positivity)
  have hlow : γ - A*η^2 ≤ excess t := by
    have h := (abs_le.mp (hT t (by linarith))).1
    unfold η
    linarith
  have side (h : ℝ) (hh : |h| ≤ η) :
      -(6+17*A)*η^2 ≤ h*(t*(1-ρ/closeDensity)-3) := by
    have h₁ : -(1/2:ℝ) ≤ h := by
      apply le_trans _ (abs_le.mp hh).1
      exact neg_le_neg hsmall.le
    have h₂ : h ≤ 1/2 := (abs_le.mp hh).2.trans hsmall.le
    have hs : t/2 ≤ t*(1+h) := by nlinarith
    have hs' : t*(1+h) ≤ 2*t := by nlinarith
    obtain ⟨h₀,hc⟩ := neighboring_error ht hs hs'
    have hu := (abs_le.mp (hT (t*(1+h)) (by linarith))).2
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hc 2) hA.le
    have ha : h^2 ≤ η^2 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh 2
    apply le_trans _ (supported_secant ht₀ h₁ line)
    change A * _ ≤ A * (4*η)^2 at hb
    linarith only [ha,hlow,hu,hb]
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hη).mp
    linarith only [side η (abs_of_pos hη).le]
  · apply (mul_le_mul_iff_right₀ hη).mp
    linarith only [side (-η) (by simp [abs_of_pos hη])]

end
end MayerRatios
