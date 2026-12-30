module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Cumulative

open Concave

variable {τ : Measure ℝ} {m : ℕ}

lemma weight_cell (ht : Thresholds 1 τ) (hm : 0 < m) (i : ℕ) :
    Mesh.weight τ 0 m i = τ.real (Mesh.cell m i) := by
  by_cases hi : i < m+1
  · simp [Mesh.weight, hi]
  have h : 2 < Mesh.point m (m+1) := by
    rw [Mesh.point_succ, Mesh.point, div_self (by positivity : (m:ℝ) ≠ 0)]
    linarith [show 0 < 1/(m:ℝ) by positivity]
  have hu := h.trans_le (Mesh.point_mono m (not_lt.mp hi))
  have hz : τ (Mesh.cell m i) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [ht.bounds] with t ht
    intro hc
    exact (not_lt_of_ge (show t ≤ 2 by simpa only [mul_one] using ht.2)) (hu.trans_le hc.1)
  simp [Mesh.weight, hi, Measure.real_def, hz]

lemma cell_difference (ht : Thresholds 1 τ) (hm : 0 < m) (i : ℕ) :
    Mesh.weight τ 0 m i =
      τ.real (Set.Iio (Mesh.point m (i+1))) - τ.real (Set.Iio (Mesh.point m i)) := by
  have := ht.law
  rw [weight_cell ht hm, Mesh.cell, ← Set.Iio_sdiff_Iio]
  exact measureReal_sdiff (Set.Iio_subset_Iio (Mesh.point_mono m (Nat.le_succ i))) measurableSet_Iio

/-- A half-open cell partition takes the left limit at the upper endpoint. -/
lemma value (ht : Thresholds 1 τ) (hm : 0 < m) (i : ℕ) :
    cumulative (Mesh.weight τ 0 m) i = τ.real (Set.Iio (Mesh.point m (i+1))) := by
  have hz : τ (Set.Iio 1) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (ht.bounds.mono fun _ h => not_lt.mpr h.1)
  unfold cumulative
  simp only [cell_difference ht hm]
  rw [sum_range_sub (fun j => τ.real (Set.Iio (Mesh.point m j)))]
  simp [Mesh.point, Measure.real_def, hz]

lemma positive (ht : Thresholds 1 τ) (hm : 0 < m) (i : ℕ) :
    0 < cumulative (Mesh.weight τ 0 m) i := by
  have := ht.law
  rw [value ht hm, Measure.real_def]
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  apply ht.support
  exact lt_add_of_pos_right _ (by positivity)

end Cumulative

end
end MayerRatios.Rods
