module

public import PivotClock.Flow

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PivotClock

open Real MeasureTheory

lemma scales {R w : ℝ} (hr : 6 ≤ R) (hw : R^4/2 ≤ w) :
    0 < R ∧ 6 ≤ w ∧ 1 ≤ rad R ∧ rad R / w ≤ 1 / R ∧ 1/R ≤ 1/6 := by
  have pr : 0 < R := by linarith
  have r3 : (6:ℝ)^3 ≤ R^3 := by gcongr
  have r4 : (6:ℝ)^4 ≤ R^4 := by gcongr
  have pw : 6 ≤ w := by linarith
  have hp : 0 < w := by linarith
  refine ⟨pr,pw,by unfold rad; linarith,?_,?_⟩
  · unfold rad
    field_simp
    linarith
  · gcongr

lemma smallBase {R w u : ℝ} (hr : 6 ≤ R) (hw : R^4/2 ≤ w)
    (he : u ≤ 1) : rad R / w ≥ (rad R - 1 + u) / w ∧ 0 < 1 - rad R / w := by
  obtain ⟨_,h,_,a,b⟩ := scales hr hw
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by linarith),by linarith⟩

/-- Small normalized pivot degrees incur a unit cost at the lower tilt. See `lem:low`. -/
theorem lowTilt (R w u : ℝ) (k : ℕ) (hr : 6 ≤ R) (hw : R^4 / 2 ≤ w)
    (he : u ≤ 1) (hk : k / w ≤ 1 - 2/R) :
    1 ≤ exp (rad R - R^2/2) * negTilt R w u k := by
  obtain ⟨pr,hw6,hl,ht,_⟩ := scales hr hw
  have pw : 0 < w := by linarith
  have pl : 0 < rad R := by linarith
  obtain ⟨hm,hp⟩ := smallBase hr hw he
  have c : (k:ℝ) * (rad R / w) ≤ (1 - 2/R) * rad R := by
    convert mul_le_mul_of_nonneg_right hk pl.le using 1
    ring
  have e : 0 ≤ rad R - R^2/2 := by unfold rad; nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
  have h : (k:ℝ) * (rad R / w) ≤ (rad R - R^2/2) * (1-rad R/w) := by
    apply c.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (show 1-1/R ≤ 1-rad R/w by linarith) e)
    unfold rad
    field_simp
    nlinarith [sq_nonneg R]
  have key : 0 ≤ rad R - R^2/2 + k * (1-(1-rad R/w)⁻¹) := by
    have d := (div_le_iff₀ hp).mpr h
    have hwl : 0 < w - rad R := sub_pos.mpr ((div_lt_one pw).mp (by linarith))
    rw [show (k:ℝ) * (1-(1-rad R/w)⁻¹) =
          -(k*(rad R/w)/(1-rad R/w)) by field_simp;ring]
    linarith
  calc
    1 ≤ exp (rad R - R^2/2 + k * (1-(1-rad R/w)⁻¹)) := one_le_exp_iff.mpr key
    _ ≤ exp (rad R - R^2/2) * (1-rad R/w)^k := by
      rw [exp_add]
      exact mul_le_mul_of_nonneg_left (boundPow hp k) (exp_pos _).le
    _ ≤ _ := by
      unfold negTilt
      gcongr

/-- Large normalized degrees incur their clock cost at the upper tilt. See `lem:high`. -/
theorem highTilt (R w u : ℝ) (k : ℕ) (hr : 6 ≤ R) (hw : R^4 / 2 ≤ w)
    (he : u ≤ 1) (hk : 1 + 2/R ≤ k / w) :
    k / w ≤ (2 * exp (-rad R - R^2/2)) * posTilt R w u k := by
  obtain ⟨pr,hw6,hl,ht,hi⟩ := scales hr hw
  have pw : 0 < w := by linarith
  have pl : 0 < rad R := by linarith
  let c := 2 * rad R / (rad R / w + 2)
  have h2 : 0 < rad R / w + 2 := by positivity
  have c0 : 1/2 ≤ c := by
    apply (le_div_iff₀ h2).mpr
    linarith
  have b : rad R + R^2/2 ≤ (1+2/R)*c := by
    unfold c
    rw [← mul_div_assoc]
    apply (le_div_iff₀ h2).mpr
    apply le_trans (mul_le_mul_of_nonneg_left (show rad R / w + 2 ≤ 1 / R + 2 by linarith)
      (by positivity))
    unfold rad
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
  have hq : (k:ℝ) / w * c - (rad R + R^2/2) ≥ k / w / 2 - 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr c0),
      show 2/R ≤ 1 by rw [div_le_iff₀ pr]; linarith]
  have hz : 0 < 1 + rad R / w := by positivity
  have hpow : exp (k / w * c) ≤ (1 + rad R / w)^k := by
    calc
      _ ≤ exp (k * log (1 + rad R / w)) := by
        apply exp_le_exp.mpr
        have a := mul_le_mul_of_nonneg_left
          (le_log_one_add_of_nonneg (show 0 ≤ rad R / w by positivity))
          (show 0 ≤ (k:ℝ) by positivity)
        convert a using 1
        unfold c
        ring
      _ = _ := by rw [exp_natCast_mul, exp_log hz]
  have main := Real.add_one_le_exp (-rad R - R^2/2 + k / w * c)
  calc
    k / w ≤ 2 * exp (-rad R - R^2/2 + k / w * c) := by linarith
    _ = 2 * exp (-rad R - R^2/2) * exp (k / w * c) := by rw [exp_add,mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hpow.trans
      unfold posTilt
      gcongr
      linarith

end PivotClock
