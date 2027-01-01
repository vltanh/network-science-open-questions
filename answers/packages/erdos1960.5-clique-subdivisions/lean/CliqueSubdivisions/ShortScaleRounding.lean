module

public import CliqueSubdivisions.ShortScaleData

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Short.Scale

open Real

namespace Scales

variable {g z δ : ℝ} {A N : ℕ} (h : Scales g z δ)
include h

lemma width_pos : 0 < width g δ := Nat.ceil_pos.mpr (rpow_pos_of_pos h.gpos _)

lemma width_bounds :
    g^(1/2+δ) ≤ (width g δ:ℝ) ∧ (width g δ:ℝ) ≤ 2*g^(1/2+δ) := by
  have hw := one_le_rpow h.one (by linarith only [h.pos] : 0 ≤ 1/2+δ)
  refine ⟨Nat.le_ceil _, ?_⟩
  have he := Nat.ceil_lt_add_one (zero_le_one.trans hw)
  unfold width
  linarith only [he, hw]

lemma width_upper : (width g δ:ℝ) ≤ 2*unitScale g^9 := by
  rw [h.unit_pow]
  exact h.width_bounds.2.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h.one (by push_cast; linarith only [h.small])) (by norm_num))

lemma depth_pos : 0 < depth g z δ := by
  have hd := h.pos
  exact Nat.ceil_pos.mpr (div_pos (mul_pos (by positivity) (zero_lt_one.trans_le h.log_one)) h.zpos)

lemma depth_bounds :
    (1+9*δ)*log g ≤ (depth g z δ:ℝ)*z ∧
    (depth g z δ:ℝ)*z ≤ (1+9*δ)*log g + z := by
  have hd := h.pos
  have hz := h.zpos
  have hl := h.log_one
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ (1+9*δ)*log g/z)
  refine ⟨(div_le_iff₀ hz).mp (Nat.le_ceil _), ?_⟩
  have ha := mul_le_mul_of_nonneg_right he.le hz.le
  rw [add_mul _ 1 z, div_mul_cancel₀ _ hz.ne', one_mul] at ha
  exact ha

lemma depth_upper : (depth g z δ:ℝ)*z ≤ 3*unitScale g := by
  linarith only [h.depth_bounds.2, h.z_one, h.log_one, h.early,
    mul_le_mul_of_nonneg_right h.small (log_nonneg h.one)]

lemma bridge_bounds : 1/200 ≤ (bridge z:ℝ)*z ∧ (bridge z:ℝ)*z ≤ 1/100 := by
  have hz := h.zpos
  have hu := (le_div_iff₀ (by positivity : 0 < 100*z)).mp
    (Nat.floor_le (by positivity : 0 ≤ 1/(100*z)))
  have hl := (div_lt_iff₀ (by positivity : 0 < 100*z)).mp (Nat.lt_floor_add_one (1/(100*z)))
  unfold bridge
  constructor <;> linarith only [hu,hl,h.tiny,h.small]

lemma bridge_pos : 0 < bridge z := by
  have h₀ := h.bridge_bounds.1
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he, Nat.cast_zero, zero_mul] at h₀
  norm_num at h₀

lemma path_length :
    2*(depth g z δ:ℝ)+bridge z+1 ≤ (1+12*δ)*(2*log g/z) := by
  rw [← mul_div_assoc, le_div_iff₀ h.zpos]
  linarith only [h.depth_bounds.2, h.bridge_bounds.2, h.z_one, h.late]

lemma roots_upper : (⌊g^(δ/16)⌋₊:ℝ) ≤ unitScale g := by
  have hg := h.gpos
  refine (Nat.floor_le (by positivity)).trans ?_
  exact rpow_le_rpow_of_exponent_le h.one (by linarith only [h.small])

lemma arms_fine (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2) : (A:ℝ) ≤ 4*g^(δ/8) := by
  have hg := h.gpos
  have hd := h.pos
  have hu : (A:ℝ) ≤ ((⌊g^(δ/16)⌋₊:ℝ)+1)^2 := by exact_mod_cast ha
  have hl := one_le_rpow h.one (by positivity : 0 ≤ δ/16)
  have hr := Nat.floor_le (by positivity : 0 ≤ g^(δ/16))
  refine hu.trans (le_trans (pow_le_pow_left₀ (by positivity)
    (show (⌊g^(δ/16)⌋₊:ℝ)+1 ≤ 2*g^(δ/16) by linarith only [hl,hr]) 2) ?_)
  rw [mul_pow, ← rpow_mul_natCast hg.le]
  norm_num
  exact (by ring_nf; rfl)

lemma arms_upper (ha : A ≤ (⌊g^(δ/16)⌋₊+1)^2) : (A:ℝ) ≤ 4*unitScale g :=
  (h.arms_fine ha).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le h.one (by linarith only [h.small])) (by norm_num))

lemma size_bounds (hn : (1-δ/100)*g/z ≤ N) (hn' : (N:ℝ) ≤ (1+δ/100)*g/z) :
    g/2 ≤ (N:ℝ)*z ∧ (N:ℝ)*z ≤ 2*g := by
  constructor <;> linarith only [(div_le_iff₀ h.zpos).mp hn, (le_div_iff₀ h.zpos).mp hn',
    mul_le_mul_of_nonneg_right h.small h.gpos.le, h.gpos]

end Scales

end CliqueSubdivisions.Short.Scale
