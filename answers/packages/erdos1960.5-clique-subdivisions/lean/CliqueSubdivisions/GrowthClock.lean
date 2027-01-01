module

public import CliqueSubdivisions.GrowthCounts

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

open Real

/-- Change of the normalized excess at a single step. -/
def slope (D : ℕ) (b : ℕ → ℕ) (n : ℕ) :=
  4 * D * √(b n:ℝ) / (n * radius D b n)

lemma affine (D : ℕ) (b : ℕ → ℕ) (n : ℕ) (u v : ℝ) :
    growthScale n D (b n) u - growthScale n D (b n) v =
      slope D b n * (u-v) := by
  unfold growthScale slope radius
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma card_edges (n : ℕ) :
    (n.choose 2 : ℝ) = n * ((n:ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih, Nat.cast_succ]
    ring

namespace Regime

variable {D : ℕ} {b : ℕ → ℕ} (h : Regime D b)
include h

lemma slope_zero : Tendsto (slope D b) atTop (𝓝 0) := by
  have ht := h.mesh_scale.const_mul (4*(D:ℝ))
  rw [mul_zero] at ht
  apply ht.congr
  intro n
  rw [slope, mul_div_assoc]

lemma slope_pos : ∀ᶠ n in atTop, 0 < slope D b n := by
  filter_upwards [eventually_gt_atTop 0, h.radius_pos, h.bpos] with n hn hr hb
  have hd := h.Dpos
  unfold slope
  positivity

lemma scale_strict : ∀ᶠ n in atTop, StrictMono (growthScale n D (b n)) := by
  filter_upwards [h.slope_pos] with n hn
  intro u v huv
  rw [← sub_pos, affine]
  exact mul_pos hn (sub_pos.mpr huv)

lemma np_bounds (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, saddle D b x n / 2 - 4/n ≤ n * probability D b x n - 1 ∧
      n * probability D b x n - 1 ≤ saddle D b x n / 2 + saddle D b x n ^ 2 := by
  filter_upwards [eventually_gt_atTop 0, h.saddle_pos x,
    (h.saddle_zero x).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn hz hz'
  exact probAt_bounds hn hz hz'.le

lemma np_one (x : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ) * probability D b x n) atTop (𝓝 1) := by
  have hv := (h.saddle_zero x).div_const 2
  have hl := (hv.sub ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 4)).add_const 1
  have hu := (hv.add ((h.saddle_zero x).pow 2)).add_const 1
  norm_num at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.np_bounds x] with n hn
    exact (le_sub_iff_add_le.mp hn.1)
  filter_upwards [h.np_bounds x] with n hn
  exact sub_le_iff_le_add.mp hn.2

lemma p_zero (x : ℝ) : Tendsto (probability D b x) atTop (𝓝 0) := by
  apply ((h.np_one x).div_atTop tendsto_natCast_atTop_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_left₀ _ (by positivity)

lemma scale_mean_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      growthScale n D (b n) (n.choose 2 * probability D b x n) =
        x + 2 * D * √(b n:ℝ) / radius D b n *
          ((n * probability D b x n - 1) - saddle D b x n / 2 - probability D b x n) := by
  filter_upwards [eventually_gt_atTop 0, h.radius_pos, h.bpos] with n hn hr hb
  have hd := h.Dpos
  rw [card_edges]
  change (D:ℝ) * √(b n:ℝ) * ((2 * _ / n - 1) / (radius D b n / 2) - 1) = _
  rw [saddle, tilt]
  field_simp
  ring

lemma scale_mean (x : ℝ) :
    Tendsto (fun n : ℕ => growthScale n D (b n) (n.choose 2 * probability D b x n))
      atTop (𝓝 x) := by
  have hl := ((h.mesh_scale.mul ((h.np_one x).const_add 4)).const_mul
    (2*(D:ℝ))).const_sub x
  have hu := ((h.small_sqrt.mul ((h.tilt_one x).pow 2)).const_mul (2*(D:ℝ))).const_add x
  norm_num at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [h.scale_mean_eq x, h.np_bounds x, h.radius_pos,
      eventually_gt_atTop 0] with n he hnp hr hn
    rw [he]
    have hw := mul_le_mul_of_nonneg_left hnp.1
      (show 0 ≤ 2 * D * √(b n:ℝ) / radius D b n by positivity)
    field_simp at hw ⊢
    linarith only [hw]
  filter_upwards [h.scale_mean_eq x, h.np_bounds x, h.radius_pos] with n he hnp hr
  rw [he]
  have hm : n * probability D b x n - 1 - saddle D b x n / 2 - probability D b x n ≤
      saddle D b x n ^ 2 := by
    linarith only [hnp.2, (probability_mem D b x n).1]
  refine add_le_add_right ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_) _
  rw [saddle]
  field_simp

lemma variance_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, slope D b n ^ 2 * n.choose 2 * probability D b x n *
      (1-probability D b x n) =
      8 * (D:ℝ)^2 * ((b n:ℝ) / (n * radius D b n ^ 2)) *
        (n * probability D b x n - probability D b x n) * (1-probability D b x n) := by
  filter_upwards [eventually_gt_atTop 0, h.radius_pos] with n hn hr
  rw [slope, card_edges, div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

lemma clock (x : ℝ) :
    Tendsto (fun n => ∑ S : EdgeSet n, independent (probability D b x n) S *
      (growthScale n D (b n) S.card - x)^2) atTop (𝓝 0) := by
  have hv := ((h.variance_scale.const_mul (8*(D:ℝ)^2)).mul
    ((h.np_one x).sub (h.p_zero x))).mul ((h.p_zero x).const_sub 1)
  have ht := hv.add (((h.scale_mean x).sub_const x).pow 2)
  norm_num at ht
  apply ht.congr'
  filter_upwards [h.variance_eq x] with n he
  let offset := growthScale n D (b n) 0 - x
  have hh (m : ℝ) : growthScale n D (b n) m - x =
      slope D b n * m + offset := by
    unfold offset
    have ha := affine D b n m 0
    rw [sub_zero] at ha
    linarith only [ha]
  simp_rw [hh]
  rw [independent_sq, he, mul_assoc (slope D b n)]

end Regime

end Growth

end CliqueSubdivisions
