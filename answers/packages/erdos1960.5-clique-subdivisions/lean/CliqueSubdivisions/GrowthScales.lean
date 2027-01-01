module

public import CliqueSubdivisions.GrowthBase
public import CliqueSubdivisions.GrowthHistogram

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

open Real

structure Regime (D : ℕ) (b : ℕ → ℕ) : Prop where
  degree : 4 ≤ D
  large : Tendsto b atTop atTop
  small : Tendsto (fun n => (b n:ℝ)^(D+1)/n) atTop (𝓝 0)

/-- Twice the excess at the nominal arrival time. -/
def radius (D : ℕ) (b : ℕ → ℕ) (n : ℕ) :=
  ((D.factorial:ℝ) * b n / n)^(1/(D:ℝ))

def tilt (D : ℕ) (b : ℕ → ℕ) (x : ℝ) (n : ℕ) :=
  1 + x/(D * √(b n:ℝ))

def saddle (D : ℕ) (b : ℕ → ℕ) (x : ℝ) (n : ℕ) :=
  radius D b n * tilt D b x n

namespace Regime

variable {D : ℕ} {b : ℕ → ℕ} (h : Regime D b)
include h

lemma Dpos : 0 < (D:ℝ) := by
  have := h.degree
  exact_mod_cast (show 0 < D by omega)

lemma Dne : D ≠ 0 := (Nat.cast_pos.mp h.Dpos).ne'

lemma bpos : ∀ᶠ n in atTop, 0 < (b n:ℝ) :=
  (h.large.eventually (eventually_gt_atTop 0)).mono fun _ hn => Nat.cast_pos.mpr hn

lemma blarge : Tendsto (fun n => (b n:ℝ)) atTop atTop :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).comp h.large

lemma sqrt_large : Tendsto (fun n => √(b n:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp h.blarge

lemma radius_pos : ∀ᶠ n in atTop, 0 < radius D b n := by
  filter_upwards [h.bpos, eventually_gt_atTop 0] with n hb hn
  unfold radius
  positivity

lemma radius_pow (n : ℕ) :
    radius D b n ^ D = (D.factorial:ℝ) * b n / n := by
  rw [radius, one_div, rpow_inv_natCast_pow (by positivity) h.Dne]

lemma small_product : Tendsto (fun n => (b n:ℝ) * radius D b n) atTop (𝓝 0) := by
  have h₁ := (h.small.const_mul (D.factorial:ℝ)).rpow_const
    (p := (D:ℝ)⁻¹) (.inr (by positivity))
  rw [mul_zero, zero_rpow (inv_ne_zero h.Dpos.ne')] at h₁
  apply h₁.congr'
  filter_upwards [h.radius_pos] with n hr
  rw [← pow_rpow_inv_natCast (mul_nonneg (Nat.cast_nonneg _) hr.le) h.Dne,
    mul_pow, h.radius_pow, pow_succ]
  congr 1
  ring

lemma radius_zero : Tendsto (radius D b) atTop (𝓝 0) := by
  apply (h.small_product.div_atTop h.blarge).congr'
  filter_upwards [h.bpos] with n hb
  exact mul_div_cancel_left₀ _ hb.ne'

lemma small_sqrt : Tendsto (fun n => √(b n:ℝ) * radius D b n) atTop (𝓝 0) := by
  apply (h.small_product.div_atTop h.sqrt_large).congr'
  filter_upwards [h.bpos] with n hb
  rw [div_eq_iff (sqrt_pos.mpr hb).ne']
  nlinarith only [congrArg (fun u => u * radius D b n) (sq_sqrt hb.le)]

lemma tilt_one (x : ℝ) : Tendsto (tilt D b x) atTop (𝓝 1) := by
  unfold tilt
  simpa only [add_zero] using ((h.sqrt_large.const_mul_atTop h.Dpos).const_div_atTop x).const_add 1

lemma tilt_pos (x : ℝ) : ∀ᶠ n in atTop, 0 < tilt D b x n :=
  (h.tilt_one x).eventually_const_lt zero_lt_one

lemma saddle_zero (x : ℝ) : Tendsto (saddle D b x) atTop (𝓝 0) := by
  unfold saddle
  simpa only [zero_mul] using h.radius_zero.mul (h.tilt_one x)

lemma saddle_pos (x : ℝ) : ∀ᶠ n in atTop, 0 < saddle D b x n :=
  (h.radius_pos.and (h.tilt_pos x)).mono fun _ hp => mul_pos hp.1 hp.2

lemma radius_log : Tendsto (fun n : ℕ => (n:ℝ) * radius D b n ^ 3 / log n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Forest.root_relative h.degree)
  filter_upwards [eventually_gt_atTop 1, h.bpos, h.radius_pos] with n hn hb hr
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hf := Forest.factor_pos (show 0 < n by omega) D
  have he : 1 / Forest.factorD D n ≤ radius D b n := by
    apply le_of_pow_le_pow_left₀ h.Dne hr.le
    rw [div_pow, one_pow, h.radius_pow, Forest.factorD, one_div (D:ℝ),
      rpow_inv_natCast_pow (by positivity) h.Dne]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show 1 ≤ D.factorial * b n from Nat.mul_pos (Nat.factorial_pos _)
      (Nat.cast_pos.mp hb))
  apply div_le_div_of_nonneg_right _ (log_pos hn').le
  rw [← mul_one (n:ℝ), mul_div_assoc, ← one_pow 3, ← div_pow, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3) (Nat.cast_nonneg _)

lemma saddle_log (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * saddle D b x n ^ 3 / log n) atTop atTop := by
  apply (((h.tilt_one x).pow 3).pos_mul_atTop (by norm_num) h.radius_log).congr
  intro n
  unfold saddle
  ring

lemma variance_scale : Tendsto (fun n => (b n:ℝ) / (n * radius D b n ^ 2)) atTop (𝓝 0) := by
  have hD := h.degree
  have h₁ := (h.radius_zero.pow (D-2)).div_const (D.factorial:ℝ)
  rw [zero_pow (by omega), zero_div] at h₁
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop 0, h.radius_pos] with n hn hr
  have hf : 0 < (D.factorial:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  rw [div_eq_div_iff hf.ne' (by positivity), ← mul_assoc, mul_right_comm,
    ← pow_add, show D-2+2 = D by omega, h.radius_pow]
  field_simp

lemma mesh_scale : Tendsto (fun n => √(b n:ℝ) / (n * radius D b n)) atTop (𝓝 0) := by
  have hD := h.degree
  have h₁ := ((h.radius_zero.pow (D-1)).div_const (D.factorial:ℝ)).div_atTop h.sqrt_large
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop 0, h.radius_pos, h.bpos] with n hn hr hb
  have hf : 0 < (D.factorial:ℝ) := by positivity
  have hn' : 0 < (n:ℝ) := by positivity
  rw [div_div, div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, mul_right_comm,
    ← pow_succ, show D-1+1 = D by omega, h.radius_pow]
  rw [div_mul_cancel₀ _ hn'.ne', mul_left_comm (√(b n:ℝ)), ← sq, sq_sqrt hb.le]

lemma tilt_shift (x : ℝ) :
    Tendsto (fun n => √(b n:ℝ) * (tilt D b x n ^ D - 1)) atTop (𝓝 x) := by
  have hs := tendsto_finsetSum (range D) (fun i _ => (h.tilt_one x).pow i)
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at hs
  have hv := hs.mul_const (x / D)
  rw [mul_div_cancel₀ _ h.Dpos.ne'] at hv
  apply hv.congr'
  filter_upwards [h.bpos] with n hb
  rw [← geom_sum_mul]
  have hd := h.Dpos
  rw [show tilt D b x n - 1 = x / (D * √(b n:ℝ)) by unfold tilt; ring]
  field_simp

lemma degree_tail (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * saddle D b x n ^ D * saddle D b x n) atTop (𝓝 0) := by
  have h₁ := (h.small_product.const_mul (D.factorial:ℝ)).mul ((h.tilt_one x).pow (D+1))
  rw [mul_zero, zero_mul] at h₁
  apply h₁.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [saddle, mul_pow, h.radius_pow, pow_succ]
  field_simp

end Regime


end Growth

end CliqueSubdivisions
