module

public import CliqueSubdivisions.ShortScaleDelay

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Short.Scale

open Real

namespace Scales

variable {g z δ : ℝ} {A N : ℕ} (h : Scales g z δ)
include h

private lemma miss_upper (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    miss N (width g δ) (bridge z) ≤ 3200*g^(-(2*δ)) := by
  have hg := h.gpos
  have hz := h.zpos
  have hb := h.size_bounds hn hn'
  have hN : (0:ℝ) < N := pos_of_mul_pos_left
    (lt_of_lt_of_le (half_pos hg) hb.1) hz.le
  let u := (width g δ:ℝ)^2 * bridge z / (8*N)
  have he : g^(2*δ) ≤ 3200 * u := by
    unfold u
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = 8*g^(2*δ)*((N:ℝ)*z) := by ring
      _ ≤ 8*g^(2*δ)*(2*g) := mul_le_mul_of_nonneg_left hb.2 (by positivity)
      _ = 16*(g^(1/2+δ))^2 := by
        rw [← rpow_mul_natCast hg.le, show (1/2+δ)*((2:ℕ):ℝ) = 2*δ+1 by push_cast; ring,
          rpow_add_one hg.ne']
        ring
      _ ≤ 16*(width g δ:ℝ)^2 := by have := h.width_bounds.1; gcongr
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left h.bridge_bounds.1 (sq_nonneg (width g δ:ℝ))]
  change exp (-u) ≤ _
  rw [exp_neg, rpow_neg hg.le, ← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (exp_pos _),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [he, add_one_le_exp u]

lemma bridge_cost (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2)
    (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    (A:ℝ)*A*miss N (width g δ) (bridge z) ≤ 51200*g^(-δ/2) := by
  have hg := h.gpos
  calc
    _ ≤ (4*g^(δ/8)) * (4*g^(δ/8)) * (3200*g^(-(2*δ))) := by
      exact mul_le_mul (mul_le_mul (h.arms_fine ha) (h.arms_fine ha) (by positivity) (by positivity))
        (h.miss_upper hn hn') (exp_pos _).le (by positivity)
    _ = 51200*(g^(δ/8)*g^(δ/8)*g^(-(2*δ))) := by ring
    _ ≤ _ := by
      rw [← rpow_add hg, ← rpow_add hg]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le h.one (by linarith only [h.pos])) (by norm_num)

lemma collision_cost (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2) :
    (2*depth g z δ:ℝ)*A*rare g z +
      (trials A (width g δ) (depth g z δ):ℝ)*(2*rare g z/width g δ) ≤
      120*g^(-δ/2) := by
  have hg := h.gpos
  have hz := h.zpos
  have hr := h.unit_pos
  have hw : (0:ℝ) < width g δ := Nat.cast_pos.mpr h.width_pos
  calc
    _ = 10*((depth g z δ:ℝ)*z)*A / (unitScale g)^4 := by
      unfold rare trials
      push_cast
      field_simp
      ring
    _ ≤ 10*(3*unitScale g)*(4*unitScale g) / (unitScale g)^4 := by
      have h₁ := h.depth_upper
      have h₂ := h.arms_upper ha
      gcongr
    _ = 120/(unitScale g)^2 := by field_simp; ring
    _ ≤ _ := by
      rw [h.unit_pow, div_eq_mul_inv, ← rpow_neg hg.le]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le h.one (by push_cast; linarith only [h.small])) (by norm_num)

lemma price_bound (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2)
    (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    price A N (width g δ) (depth g z δ) (bridge z) (rate z δ) δ (rare g z) ≤ g^(-δ/3) := by
  have hg := h.gpos
  calc
    _ ≤ 60000*g^(-δ/2) := by
      unfold price
      linarith only [h.bridge_cost ha hn hn', h.delay_cost ha, h.collision_cost ha,
        rpow_pos_of_pos hg (-δ/2)]
    _ ≤ g^(δ/6)*g^(-δ/2) := mul_le_mul_of_nonneg_right h.slack (by positivity)
    _ = _ := by rw [← rpow_add hg, show δ/6 + -δ/2 = -δ/3 by ring]

end Scales

end CliqueSubdivisions.Short.Scale
