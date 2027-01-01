module

public import CliqueSubdivisions.GrowingScaleGrid

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.GrowingPivot.Bracket

open Pivot Forest Bare

namespace ScaleGrid

variable {n D : ℕ} {L x R η α : ℝ}

lemma radius_bound (h : Bounds D α) (hn : 0 < n) :
    saddle D (3*α/2) n ≤ (n:ℝ)^α*saddle D (-α) n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp := h.positive
  unfold saddle
  rw [← Real.rpow_add (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hn'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.four h.pos.le,h.pos]

lemma power_bound (h : Bounds D α) (hn : 0 < n) : ((n:ℝ)^α)^2 ≤ n := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply le_trans _ (Real.rpow_one (n:ℝ)).le
  apply Real.rpow_le_rpow_of_exponent_le hn'
  push_cast
  linarith only [h.tiny]

lemma late_decay (h : Bounds D α) :
    ∀ᶠ n : ℕ in atTop, 2*saddle D (3*α/2) n ≤ 1/((n:ℝ)^α)^2 := by
  have ht : (3*α/2-1)/D < -(α*(↑(2:ℕ):ℝ)) := by
    have hp := h.positive
    push_cast
    field_simp
    linarith only [h.first,h.pos]
  filter_upwards [smaller ht 2] with n hn
  rw [Real.rpow_neg (by positivity),Real.rpow_mul_natCast (by positivity),← one_div] at hn
  exact hn

lemma early_gain (h : Bounds D α) :
    ∀ᶠ n : ℕ in atTop, 8*((n:ℝ)^α)^4 ≤ n*saddle D (-α) n ^ 3 := by
  have ht : α*(↑(4:ℕ):ℝ) < exponent D (-α) 3 := by
    push_cast
    linarith only [h.pos,h.lower_gap]
  filter_upwards [smaller ht 8,eventually_gt_atTop 0] with n hh hn
  rw [Real.rpow_mul_natCast (by positivity)] at hh
  rw [power_eq hn]
  exact hh

lemma scale_bound (hl : 0 < L) (hx : L/2 ≤ x) (hg : 8*R^4 ≤ n*L^3) :
    R^2 ≤ scale n x := by
  apply Real.le_sqrt_of_sq_le
  have hs := pow_le_pow_left₀ (half_pos hl).le hx 3
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),hg]

lemma remote_bound (hn : 1 < n) (hl : 0 < L) (hx : L/2 ≤ x)
    (hg : 8*131072 ≤ (n:ℝ)*L^3/Real.log n) : 131072 ≤ (n:ℝ)*x^3/Real.log n := by
  have hs := pow_le_pow_left₀ (half_pos hl).le hx 3
  have hp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  apply (le_div_iff₀ hp).mpr
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),(le_div_iff₀ hp).mp hg]

lemma mesh_eventually (h : Bounds D α) (hp : 0 < η) (he : η ≤ 1/1000) :
    ∀ᶠ n : ℕ in atTop,
      Mesh n (saddle D (-α) n) (saddle D (3*α/2) n) η ((n:ℝ)^α) := by
  filter_upwards [eventually_gt_atTop 1,late_decay h,early_gain h,
    (pow_infty h.pos).eventually (eventually_ge_atTop 2),
    (pow_infty h.pos).eventually (eventually_ge_atTop (2/η)),
    h.late.zero.eventually_le_const (show (0:ℝ) < 1/40000 by norm_num),
    h.late.zero.eventually_le_const (show 0 < η/16 by positivity),
    h.early.fast.eventually (eventually_ge_atTop (8*131072))] with n hn hu hg hR hR' hs ht hr
  have hn' : 0 < n := by omega
  have hL := saddle_pos hn' D (-α)
  have h₁ : 1 ≤ (n:ℝ)^α := by linarith only [hR]
  refine ⟨hn',hL,saddle_pos hn' _ _,hp,he,h₁,radius_bound h hn',?_⟩
  intro x hl hx
  have hh := scale_bound hL hl hg
  have hd : 2 ≤ scale n x := by
    linarith only [pow_le_pow_left₀ (by norm_num) hR 2,hh]
  have hb : Band n x := ⟨hn,(half_pos hL).trans_le hl,by linarith only [hs,hx],hd⟩
  refine ⟨hb,hp,he,by linarith only [ht,hx],h₁,power_bound h hn',hx.trans hu,?_,
    remote_bound hn hL hl hr⟩
  have hm := (div_le_iff₀ hp).mp hR'
  apply (div_le_iff₀ hb.scale_pos).mpr
  linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (n:ℝ)^α by positivity),
    mul_le_mul_of_nonneg_left hh hp.le]

end ScaleGrid

end CliqueSubdivisions.GrowingPivot.Bracket
