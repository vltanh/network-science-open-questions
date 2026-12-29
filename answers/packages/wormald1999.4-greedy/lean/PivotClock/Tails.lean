module

public import PivotClock.Tilts

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PivotClock

open Real MeasureTheory

private lemma decay (j w v : ℝ) (k : ℕ) (hj : 0 ≤ j)
    (hw : 6 ≤ w) (hv : j ≤ v) (hm : v ≤ w) (hk : 1/2 ≤ k/w) :
    (1 - v/w)^(k-1) ≤ exp (-j/3) := by
  have pw : 0 < w := by linarith
  rw [le_div_iff₀ pw] at hk
  have kp : 1 ≤ k := by exact_mod_cast (show (1:ℝ) ≤ k by linarith)
  have hsub : 0 ≤ 1 - v/w := sub_nonneg.mpr ((div_le_one pw).mpr hm)
  have h : 1 - v/w ≤ exp (-(v/w)) := by linarith [add_one_le_exp (-(v/w))]
  apply le_trans (pow_le_pow_left₀ hsub h (k-1))
  rw [← exp_natCast_mul,exp_le_exp,Nat.cast_sub kp,Nat.cast_one]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1-w/3 by linarith) (show 0 ≤ v by linarith)]

/-- A pointwise penalty controls elapsed time and the loss in the derivative. See `lem:cost`. -/
theorem localCost (R j w u v : ℝ) (k : ℕ) (hr : 6 ≤ R) (hj : 0 ≤ j)
    (hw : R^4/2 ≤ w) (he : u ≤ 1) (hv : j ≤ v) (hm : v ≤ w) :
    |1 - k / w| ≤ 2/R + pen R w u k ∧
    debit w v k ≤ exp (-j/3) * (k / w) + pen R w u k := by
  obtain ⟨pr,hw6,hl,_,_⟩ := scales hr hw
  have pw : 0 < w := by linarith
  have hn := smallBase hr hw he
  have nn : 0 ≤ exp (rad R - R^2/2) * negTilt R w u k := by
    have hz : 0 < 1 - (rad R - 1 + u)/w := by linarith [hn.1,hn.2]
    unfold negTilt
    positivity
  have np : 0 ≤ 2 * exp (-rad R - R^2/2) * posTilt R w u k := by
    have hz : 0 ≤ rad R + 1 - u := by linarith
    unfold posTilt
    positivity
  have pe : 0 ≤ pen R w u k := add_nonneg nn np
  have lo (h : k/w ≤ 1-2/R) : 1 ≤ pen R w u k :=
    (lowTilt R w u k hr hw he h).trans (le_add_of_nonneg_right np)
  have hi (h : 1+2/R ≤ k/w) : k/w ≤ pen R w u k :=
    (highTilt R w u k hr hw he h).trans (le_add_of_nonneg_left nn)
  have pq : 0 ≤ k/w := by positivity
  have pg : 0 ≤ 2/R := by positivity
  constructor
  · rw [abs_le]
    constructor
    · by_cases h : 1+2/R ≤ k/w
      · linarith [hi h]
      · linarith
    · by_cases h : k/w ≤ 1-2/R
      · linarith [lo h]
      · linarith
  · unfold debit
    by_cases h : 1/2 ≤ k/w
    · apply le_trans _ (le_add_of_nonneg_right pe)
      rw [mul_comm (exp _)]
      exact mul_le_mul_of_nonneg_left (decay j w v k hj hw6 hv hm h) pq
    · have lh : k/w ≤ 1-2/R := by
        have g : 2/R ≤ 1/2 := (div_le_iff₀ pr).mpr (by linarith)
        linarith
      have p0 : 0 ≤ 1-v/w := sub_nonneg.mpr ((div_le_one pw).mpr hm)
      have p1 : 1-v/w ≤ 1 := sub_le_self _ (div_nonneg (hj.trans hv) pw.le)
      have c : (1-v/w)^(k-1) ≤ 1 := pow_le_one₀ p0 p1
      have e := mul_nonneg (exp_pos (-j/3)).le pq
      linarith [lo lh,mul_le_mul_of_nonneg_left c pq]

end PivotClock
