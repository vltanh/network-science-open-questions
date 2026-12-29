module

public import Critical.Trace

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Critical

variable {V : Type} [Fintype V]

private lemma secant (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ y : ℝ, a < y ∧ y < b ∧ rate b - rate a = Real.log (y*(1-y)) * (b-a) := by
  have hc : Continuous rate := by
    unfold rate
    exact (Real.continuous_mul_log.sub
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))).sub
        (continuous_const.mul continuous_id')
  have hd (y : ℝ) (hy : y ∈ Set.Ioo a b) :
      HasDerivAt rate (Real.log (y*(1-y))) y := by
    have hp := ha.trans_lt hy.1
    have hq := sub_pos.mpr (hy.2.trans_le hb)
    have h := ((Real.hasDerivAt_mul_log hp.ne').sub
      ((Real.hasDerivAt_mul_log hq.ne').comp y
        ((hasDerivAt_id' y).const_sub 1))).sub ((hasDerivAt_id' y).const_mul 2)
    rw [Real.log_mul hp.ne' hq.ne']
    convert h using 1
    · rfl
    ring
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope rate (fun y => Real.log (y*(1-y)))
    hab hc.continuousOn hd
  exact ⟨y,hy.1,hy.2,(eq_div_iff (sub_pos.mpr hab).ne').mp h |>.symm⟩

/-- Tangent through the origin for the counting exponent. See `lem:peak`. -/
theorem entropyPeak (u x : ℝ) (hu : 1/2 < u) (hv : u < 1)
    (he : Real.log (1-u) = -2*u) (hx : 0 ≤ x) (hy : x ≤ 1) :
    rate x ≤ x * Real.log (u*(1-u)) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < 1-u := by linarith
  have hu' : rate u = u * Real.log (u*(1-u)) := by
    unfold rate
    rw [Real.log_mul hu0.ne' hv0.ne',he]
    ring
  rcases lt_or_ge x (1-u) with h|h
  · rcases hx.eq_or_lt with rfl|hx'
    · simp [rate]
    obtain ⟨y,ha,hb,e⟩ := secant 0 x le_rfl hy hx'
    have hl := Real.log_le_log (mul_pos ha (sub_pos.mpr (hb.trans_le hy)))
      (show y*(1-y) ≤ u*(1-u) by
        nlinarith [mul_nonneg (show 0 ≤ 1-u-y by linarith) (show 0 ≤ u-y by linarith)])
    have hz : rate 0 = 0 := by simp [rate]
    linarith [mul_le_mul_of_nonneg_left hl hx]
  rcases lt_trichotomy x u with hxu|rfl|hux
  · obtain ⟨y,ha,hb,e⟩ := secant x u hx hv.le hxu
    have hl := Real.log_le_log (mul_pos hu0 hv0)
      (show u*(1-u) ≤ y*(1-y) by
        nlinarith [mul_nonneg (show 0 ≤ y-(1-u) by linarith) (sub_nonneg.mpr hb.le)])
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hxu.le)]
  · exact hu'.le
  · obtain ⟨y,ha,hb,e⟩ := secant u x hu0.le hy hux
    have hl := Real.log_le_log (mul_pos (hu0.trans ha) (sub_pos.mpr (hb.trans_le hy)))
      (show y*(1-y) ≤ u*(1-u) by
        nlinarith [mul_nonneg (show 0 ≤ y-(1-u) by linarith) (sub_nonneg.mpr ha.le)])
    linarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hux.le)]

end Critical
