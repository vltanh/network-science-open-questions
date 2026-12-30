module

public import MayerRatios.WallGrid
public import MayerRatios.Trial

@[expose] public section

namespace MayerRatios.Counts

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {L : ℝ} {j : ℕ} {b h K u t r x : ℝ}

lemma trial_bound (hL : 1 ≤ L)
    (hz : Real.log (grand (trials L) t) / speed L ≤ t - 3 * Real.log L + K)
    (hu : 0 < u) (hu' : u ≤ 1) (hj : (j:ℝ)+u ≤ side L)
    (hn : shortfall (speed L) t (grid j) ≤ h)
    (he : event (trials L) (speed L) t (Set.Iic h) ≤ Real.exp (-speed L * b)) :
    b ≤ allowanceWall K + shortfall (speed L) t (grid j) - 39 * Real.log u :=
  bound (law L) (speed_pos hL) hL hz hu hu'
    (freeTrial hL hu hu' hj) ((single (law L) (A := Set.Iic h) hn).trans he)
      (count_upper hL (by linarith))

/-- Beyond the rounding threshold the extra layer pays even for tiny displacements. -/
lemma log_payment (hh : 0 < h) (hh' : h < 3) (hr : 0 < r) (hx : 0 < x) (hx' : x ≤ 1)
    (hbig : h < 3*r*x) :
    -r*(1-x)-39*Real.log x ≤ 39 * (Real.log 234 - Real.log h) := by
  rcases le_total x (1/2) with hl|hl
  · have ht := Real.log_le_log hh hbig.le
    rw [Real.log_mul (by positivity) hx.ne',Real.log_mul (by norm_num) hr.ne'] at ht
    have ht' := Real.log_le_sub_one_of_pos (by positivity : 0 < r/78)
    rw [Real.log_div hr.ne' (by norm_num)] at ht'
    rw [show (234:ℝ) = 3*78 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [ht,ht',mul_le_mul_of_nonneg_left hl hr.le]
  have he := Real.log_le_log hh (show h ≤ 234*x by linarith)
  rw [Real.log_mul (by norm_num) hx.ne'] at he
  linarith only [he,mul_nonneg hr.le (sub_nonneg.mpr hx')]

def upperCost (K h : ℝ) := allowanceWall K + 39 * (Real.log 234 - Real.log h) + 1

lemma trial_conflict (hL : 1 ≤ L) (ht : 0 < t)
    (hz : Real.log (grand (trials L) t) / speed L ≤ t - 3 * Real.log L + K)
    (hh : 0 < h) (hh' : h < 3) (hb : allowanceWall K + 3 < b)
    (hprob : event (trials L) (speed L) t (Set.Iic h) ≤ Real.exp (-speed L * b))
    (hzero : event (trials L) (speed L) t (Set.Iic 0) ≤ Real.exp (-speed L * upperCost K h)) :
    False := by
  have hpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let m := ⌊side L⌋₊
  have hs := (side_bounds hL).2.2
  have hm : 1 ≤ m := Nat.le_floor (by simpa)
  have hl : (m:ℝ) ≤ side L := Nat.floor_le (by linarith)
  have hu : side L < (m:ℝ)+1 := Nat.lt_floor_add_one _
  let θ := side L - m
  have hθ : 0 ≤ θ := sub_nonneg.mpr hl
  have hθ' : θ ≤ 1 := by unfold θ; linarith
  have he : side L = m + θ := by unfold θ; ring
  have hr : 0 < t/L := by positivity
  rcases le_or_gt (3*(t/L)*θ) h with hsmall|hbig
  · have hcast : ((m-1:ℕ):ℝ)+1 = m := by rw [Nat.cast_sub hm]; push_cast; ring
    have hn := inner (j := m-1) hL ht (by rw [hcast]; exact he) hθ
    have hl' := trial_bound hL hz zero_lt_one le_rfl (hcast.le.trans hl)
      (hn.trans hsmall) hprob
    rw [Real.log_one] at hl'
    linarith only [hl',hb,hh',hn,hsmall]
  have hθ₀ := hθ.lt_of_ne (by rintro heq; rw [← heq,mul_zero] at hbig; linarith)
  have hn := outer hL ht he hθ'
  have hy := hn.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (sub_nonneg.mpr hθ'))
  have hu' := trial_bound hL hz hθ₀ hθ' he.ge hy hzero
  have hv := log_payment hh hh' hr hθ₀ hθ' hbig
  unfold upperCost at hu'
  linarith

end
end MayerRatios.Counts
