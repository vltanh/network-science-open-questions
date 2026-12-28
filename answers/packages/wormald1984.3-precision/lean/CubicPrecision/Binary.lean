module

public import CubicPrecision.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubicPrecision

variable {F : ℕ} {x y : ℚ}

theorem unit_pos (F : ℕ) (x : ℚ) : 0 < unitAt F x := div_pos (zpow_pos (by norm_num) _) (by positivity)

theorem nonneg_chop (F : ℕ) (x : ℚ) : 0 ≤ chop F x :=
  mul_nonneg (Nat.cast_nonneg _) (unit_pos F x).le

theorem below (F : ℕ) (hx : 0 ≤ x) : chop F x ≤ x :=
  (le_div_iff₀ (unit_pos F x)).mp (Nat.floor_le (div_nonneg hx (unit_pos F x).le))

theorem leading (F : ℕ) (hx : 0 < x) : (2:ℚ)^(Int.log 2 x) ≤ chop F x := by
  have h : (2:ℚ)^(Int.log 2 x) ≤ x := by
    simpa using (Int.zpow_log_le_self (b:=2) (by decide) hx)
  have ha : ((2^(F-1):ℕ):ℚ) * unitAt F x = (2:ℚ)^(Int.log 2 x) := by
    push_cast
    unfold unitAt
    field_simp
  have hf := Nat.le_floor ((le_div_iff₀ (unit_pos F x)).mpr (ha.le.trans h))
  rw [← ha]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) (unit_pos F x).le

theorem chop_zero (F : ℕ) : chop F 0 = 0 := by simp [chop]

theorem fixed (F : ℕ) (hx : 0 ≤ x) : chop F (chop F x) = chop F x := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [chop_zero]
  have hpos : 0 < chop F x := lt_of_lt_of_le (zpow_pos (by norm_num) _) (leading F h)
  have hz : Int.log 2 (chop F x) = Int.log 2 x := by
    refine le_antisymm (Int.log_mono_right hpos (below F h.le)) ?_
    apply (Int.zpow_le_iff_le_log (b:=2) (by decide) hpos).mp
    simpa using leading F h
  have hu : unitAt F (chop F x) = unitAt F x := by simp [unitAt, hz]
  rw [chop, hu]
  unfold chop
  rw [mul_div_cancel_right₀ _ (unit_pos F x).ne', Nat.floor_natCast]

theorem monotone_chop (F : ℕ) (hx : 0 ≤ x) (h : x ≤ y) : chop F x ≤ chop F y := by
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0, chop_zero]; exact nonneg_chop _ _
  rcases (Int.log_mono_right (b:=2) h0 h).eq_or_lt with hl|hl
  · have hu : unitAt F x = unitAt F y := by simp [unitAt, hl]
    unfold chop
    rw [hu]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.floor_mono (div_le_div_of_nonneg_right h (unit_pos F y).le)))
      (unit_pos F y).le
  have hx' : x < (2:ℚ)^(Int.log 2 x+1) := by
    simpa using Int.lt_zpow_succ_log_self (b:=2) (by decide) x
  exact (below F hx).trans (hx'.le.trans
    ((zpow_le_zpow_right₀ (by norm_num) (show Int.log 2 x+1 ≤ Int.log 2 y by omega)).trans
      (leading F (h0.trans_le h))))

/-- The downward binary truncation contract, `lem:chop`. -/
theorem chopping {F : ℕ} (hF : 1 ≤ F) {x : ℚ} (hx : 0 ≤ x) :
    (1 - 2 / (2:ℚ)^F)*x ≤ chop F x ∧ chop F x ≤ x ∧ chop F (chop F x) = chop F x := by
  refine ⟨?_, below F hx, fixed F hx⟩
  rcases hx.eq_or_lt with h|h
  · subst x; simp [chop_zero]
  have hz := (leading F h).trans (below F hx)
  have hu : unitAt F x ≤ (2 / (2:ℚ)^F)*x := by
    calc
      _ ≤ x / (2:ℚ)^(F-1) := div_le_div_of_nonneg_right hz (by positivity)
      _ = _ := by rw [pow_sub₀ _ (by norm_num) hF]; field_simp
  have ha := (div_lt_iff₀ (unit_pos F x)).mp (Nat.lt_floor_add_one (x / unitAt F x))
  unfold chop
  linarith only [hu, ha]

end CubicPrecision
