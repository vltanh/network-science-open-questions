module

public import MayerRatios.RodsLimitCells

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Approx

variable {t : ℝ} {x y : Axis}

lemma point_measurable (m : ℕ) : Measurable (point m) := by
  unfold point
  apply Measurable.nat_floor
  fun_prop

lemma lower_point (m : ℕ) (x : Axis) :
    ((m:ℝ)+1)*(x 0+m) < (point m x:ℝ)+1 :=
  Nat.lt_floor_add_one _

lemma upper_point (x : Axis) :
    ∀ᶠ m : ℕ in atTop, (point m x:ℝ) ≤ ((m:ℝ)+1)*(x 0+m) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (-x 0))]
    with m hm
  exact Nat.floor_le (mul_nonneg (by positivity) (by linarith))

lemma gap_accepts (ht : 1 ≤ t) (hd : t ≤ x 0-y 0) :
    ∀ᶠ m : ℕ in atTop, m+1+index m t + point m y ≤ point m x := by
  filter_upwards [upper_point y] with m hy
  have hi : (index m t:ℝ) ≤ (t-1)*m :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg _))
  have h : ((m+1+index m t + point m y:ℕ):ℝ) < ((point m x+1:ℕ):ℝ) := by
    push_cast
    linarith [lower_point m x, mul_le_mul_of_nonneg_left hd
      (show 0 ≤ (m:ℝ)+1 by positivity)]
  exact Nat.le_of_lt_succ (by exact_mod_cast h)

lemma gap_rejects (hd : x 0-y 0 < t) :
    ∀ᶠ m : ℕ in atTop, point m x < m+1+index m t + point m y := by
  have hp := sub_pos.mpr hd
  filter_upwards [upper_point x, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((x 0-y 0+1)/(t-(x 0-y 0))))] with m hx hm
  have hi : (t-1)*(m:ℝ) < (index m t:ℝ)+1 := Nat.lt_floor_add_one _
  have h : (point m x:ℝ) < ((m+1+index m t + point m y:ℕ):ℝ) := by
    push_cast
    linarith [lower_point m y, (div_lt_iff₀ hp).mp hm]
  exact_mod_cast h

/-- A gap equal to the threshold is accepted, including both endpoints. -/
lemma gap_limit (ht : 1 ≤ t) (x y : Axis) :
    ∀ᶠ m : ℕ in atTop,
      m+1+index m t ≤ point m x - point m y + (point m y - point m x) ↔
        t ≤ |x 0-y 0| := by
  by_cases h : t ≤ |x 0-y 0|
  · rw [le_abs, neg_sub] at h
    rcases h with h|h
    · filter_upwards [gap_accepts ht h] with m hm
      exact iff_of_true (by omega) (le_abs.mpr (Or.inl h))
    · filter_upwards [gap_accepts ht h] with m hm
      exact iff_of_true (by omega) (le_abs.mpr (Or.inr (by rwa [neg_sub])))
  · have hx := (le_abs_self (x 0-y 0)).trans_lt (not_le.mp h)
    have hy : y 0-x 0 < t := by
      rw [← neg_sub]
      exact (neg_le_abs _).trans_lt (not_le.mp h)
    filter_upwards [gap_rejects hx, gap_rejects hy] with m hm hm'
    exact iff_of_false (by omega) h

lemma strict_order (h : y 0 < x 0) : ∀ᶠ m : ℕ in atTop, point m y < point m x := by
  have hp := sub_pos.mpr h
  filter_upwards [upper_point y, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1/(x 0-y 0)))] with m hy hm
  have h' : (point m y:ℝ) < point m x := by
    linarith [lower_point m x, (div_lt_iff₀ hp).mp hm]
  exact_mod_cast h'

lemma cutoff_limit (s : Option ℝ) (x : Axis) :
    ∀ᶠ m : ℕ in atTop, point m x < cutoff m s ↔ before s x := by
  cases s with
  | none =>
    filter_upwards [upper_point x, tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (x 0))] with m hx hm
    have h' : x 0 + m < ((m:ℝ)+1)^2 := by nlinarith [sq_nonneg (m:ℝ)]
    have hu : (point m x:ℝ) < (((m+1)^3:ℕ):ℝ) := by
      push_cast
      rw [pow_succ' _ 2]
      exact hx.trans_lt (mul_lt_mul_of_pos_left h' (by positivity))
    exact iff_of_true (by simpa only [cutoff] using (Nat.cast_lt.mp hu)) trivial
  | some t =>
    rcases le_or_gt (x 0) t with h|h
    · filter_upwards with m
      refine iff_of_true (Nat.lt_succ_of_le ?_) h
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left
        (add_le_add_left h _) (show 0 ≤ (m:ℝ)+1 by positivity))
    · filter_upwards [strict_order (x := x) (y := fun _ => t) h] with m hm
      exact iff_of_false (not_lt.mpr hm) (not_le.mpr h)

end Approx

end
end MayerRatios.Rods
