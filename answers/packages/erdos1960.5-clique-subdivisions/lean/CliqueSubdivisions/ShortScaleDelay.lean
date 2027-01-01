module

public import CliqueSubdivisions.ShortScaleRounding

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Short.Scale

open Real

namespace Scales

variable {g z δ : ℝ} {A : ℕ} (h : Scales g z δ)
include h

private lemma log_rate : (1-2*δ)*z/4 ≤ log (base (rate z δ) δ) := by
  let x := (1-δ)*rate z δ/2
  have hx : 0 < x := div_pos (mul_pos
    (by linarith only [h.small] : 0 < 1-δ) h.rate_pos) (by norm_num)
  have hu : x ≤ z/4 := by
    unfold x
    linarith only [mul_pos h.pos h.rate_pos, h.rate_bounds.2]
  have hl : (1-5*δ/4)*z/4 ≤ x := by
    unfold x rate
    linarith only [mul_nonneg (sq_nonneg δ) h.zpos.le]
  have hi : x-x^2 ≤ 1-(1+x)⁻¹ := by
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith only [pow_nonneg hx.le 3]
  refine le_trans ?_ (hi.trans (one_sub_inv_le_log_of_pos (by positivity)))
  linarith only [hl, pow_le_pow_left₀ hx.le hu 2,
    mul_le_mul_of_nonneg_right h.tiny h.zpos.le, mul_pos h.pos h.zpos]

lemma depth_gain :
    g^(1/4+5*δ/4) ≤ base (rate z δ) δ ^ depth g z δ := by
  have ht : 0 < base (rate z δ) δ :=
    zero_lt_one.trans_le (base_bounds h.pos (by linarith only [h.small]) h.rate_pos h.slow).1
  have hx : 0 ≤ 1-2*δ := by linarith only [h.small]
  rw [← log_le_log_iff (rpow_pos_of_pos h.gpos _) (by positivity), log_rpow h.gpos, log_pow]
  calc
    _ ≤ (1+9*δ)*log g*(1-2*δ)/4 := by
      have hl : 1/4+5*δ/4 ≤ (1+9*δ)*(1-2*δ)/4 := by
        linarith only [mul_le_mul_of_nonneg_right h.small h.pos.le, h.pos]
      linarith only [mul_le_mul_of_nonneg_right hl (log_nonneg h.one)]
    _ ≤ depth g z δ * ((1-2*δ)*z/4) := by
      linarith only [mul_le_mul_of_nonneg_right h.depth_bounds.1 hx]
    _ ≤ _ := mul_le_mul_of_nonneg_left h.log_rate (Nat.cast_nonneg _)

private lemma root_width :
    √((4*width g δ:ℕ):ℝ) ≤ 3 * g^(1/4+δ/2) := by
  have hg := h.gpos
  rw [sqrt_le_left (by positivity), Nat.cast_mul, Nat.cast_ofNat, mul_pow,
    ← rpow_mul_natCast hg.le]
  rw [show (1/4+δ/2)*((2:ℕ):ℝ) = 1/2+δ by push_cast; ring]
  linarith only [h.width_bounds.2, rpow_pos_of_pos hg (1/2+δ)]

lemma delay_cost (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2) :
    A * delay (width g δ) (depth g z δ) (rate z δ) δ ≤ 24*g^(-δ/2) := by
  have hg := h.gpos
  have ht := (rpow_pos_of_pos hg _).trans_le h.depth_gain
  rw [delay, ← mul_div_assoc, div_le_iff₀ ht]
  calc
    _ ≤ (4*g^(δ/8)) * (2*(3*g^(1/4+δ/2))) := by
      have h₁ := h.arms_fine ha
      have h₂ := h.root_width
      gcongr
    _ = 24*(g^(δ/8)*g^(1/4+δ/2)) := by ring
    _ ≤ 24*(g^(-δ/2)*g^(1/4+5*δ/4)) := by
      rw [← rpow_add hg, ← rpow_add hg]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le h.one (by linarith only [h.pos])) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left h.depth_gain (by positivity)

end Scales

end CliqueSubdivisions.Short.Scale
