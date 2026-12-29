module

public import DisjointDensity.RoundingDefs
public import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

open Real

private theorem sin_chord (a x b : ℝ) (ha : 0 ≤ a) (hb : b ≤ π) (hab : a < b)
    (hax : a ≤ x) (hxb : x ≤ b) :
    (b - x) * sin a + (x - a) * sin b ≤ sin x * (b - a) := by
  have hp := sub_pos.mpr hab
  let u := (b-x)/(b-a)
  let v := (x-a)/(b-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) hp.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) hp.le
  have he : u + v = 1 := by unfold u v; field_simp; ring
  have hx : u * a + v * b = x := by unfold u v; field_simp; ring
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show a ∈ Set.Icc 0 π from ⟨ha, hab.le.trans hb⟩)
    (show b ∈ Set.Icc 0 π from ⟨ha.trans hab.le, hb⟩) hu hv he
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hx] at h
  rw [← div_le_iff₀ hp, add_div, mul_div_right_comm, mul_div_right_comm (x-a)]
  exact h

private theorem angle_aux {z b ρ : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2) (hρ : ρ ≤ 1)
    (hmin : -(1-z) ≤ ρ) (hjoint : b - 3/2 * (1-z) ≤ ρ) :
    z * (π/2 + b) ≤ π/2 + arcsin ρ := by
  have hs := sin_arcsin (show -1 ≤ ρ by linarith) hρ
  have hbz := mul_le_of_le_one_left hb hz'
  have hp := mul_nonneg (sub_nonneg.mpr pi_gt_three.le) (sub_nonneg.mpr hz')
  rcases le_total 0 ρ with hpos|hneg
  · have h := sin_le (arcsin_nonneg.mpr hpos)
    rw [hs] at h
    linarith only [h, hjoint, hbz, hp]
  have hn := arcsin_nonpos.mpr hneg
  have hu := neg_pi_div_two_le_arcsin ρ
  rcases le_total (-arcsin ρ) (π/6) with hle|hle
  · have h := sin_chord 0 (-arcsin ρ) (π/6) le_rfl (by linarith [pi_pos])
      (by positivity) (by linarith) hle
    rw [sin_zero, sin_pi_div_six, sin_neg, hs] at h
    linarith only [h, mul_le_mul_of_nonneg_left hjoint pi_pos.le,
      mul_nonneg hb (sub_nonneg.mpr pi_gt_three.le), hbz]
  · have h := sin_chord (π/6) (-arcsin ρ) (π/2) (by positivity) (by linarith [pi_pos])
      (by linarith [pi_pos]) hle (by linarith)
    rw [sin_pi_div_six, sin_pi_div_two, sin_neg, hs] at h
    linarith only [h, mul_le_mul_of_nonneg_left hmin pi_pos.le,
      mul_le_mul_of_nonneg_left (show b ≤ π/6 by linarith [pi_gt_three]) hz]

/-- The hyperplane estimate for the contribution of one eligible arc. See `eq:angle`. -/
theorem angle (z b ρ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hρ : ρ ≤ 1) (hmin : -(1 - z) ≤ ρ) (hjoint : b - 3/2 * (1-z) ≤ ρ) :
    z * (1/2 + b / Real.pi) ≤ hemisphere ρ := by
  apply le_of_mul_le_mul_right _ pi_pos
  unfold hemisphere
  rw [mul_assoc, add_mul, add_mul, div_mul_cancel₀ _ pi_pos.ne', div_mul_cancel₀ _ pi_pos.ne']
  linarith only [angle_aux hz hz' hb hb' hρ hmin hjoint]

/-- Piecewise evaluation of the integrated lower bound for an arc. See `eq:profile`. -/
theorem curve (c R : ℝ) (hc : 0 < c) (hR : 1 ≤ R) :
    let m := min (R / c) c
    scoreCurve c R = m/2 + 7*m/(44*(c+1/c)*R) * max 0 (m - (R-1)/c) := by
  have hp : 0 < R := by linarith
  unfold scoreCurve
  dsimp only
  split
  · next h =>
    rw [min_eq_left ((div_le_iff₀ hc).mpr (by nlinarith))]
    have ht : R / c - (R - 1) / c = 1 / c := by ring
    rw [ht, max_eq_right (by positivity)]
    field_simp
  · next h =>
    rw [min_eq_right ((le_div_iff₀ hc).mpr (by nlinarith))]
    rw [mul_max_of_nonneg _ _ (by positivity), add_max, mul_zero, add_zero]
    congr 1
    field_simp
    ring

end DisjointDensity
