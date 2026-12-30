module

public import MayerRatios.RodsLimitGeometry
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Approx

open Concave

variable {τ : Measure ℝ} {m : ℕ}

def test (m : ℕ) (x y : Axis) (k : ℕ) : ℝ :=
  if m+1+k ≤ point m x - point m y + (point m y - point m x) then 1 else 0

lemma factor_integral (ht : Thresholds 1 τ) (hm : 0 < m) (x y : Axis) :
    (∫ t, test m x y (index m t) ∂τ) =
    factor m (Mesh.weight τ 0 m) (point m x) (point m y) := by
  rw [sample_integral ht hm, factor]
  apply sum_congr rfl
  intro i _
  simp [test, mul_ite]

lemma test_limit (x y : Axis) {t : ℝ} (ht : 1 ≤ t) :
    Tendsto (fun m => test m x y (index m t)) atTop
      (𝓝 ((Set.Iic |x 0-y 0|).indicator (fun _ => (1:ℝ)) t)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [gap_limit ht x y] with m hm
  simp only [test, hm, Set.indicator, Set.mem_Iic]

lemma factor_limit (ht : Thresholds 1 τ) (x y : Axis) :
    Tendsto (fun m => factor m (Mesh.weight τ 0 m) (point m x) (point m y)) atTop
      (𝓝 (1 - thresholdGas τ (x-y))) := by
  have := ht.law
  let g (m : ℕ) (t : ℝ) := test m x y (index m t)
  have hc : Tendsto (fun m => ∫ t, g m t ∂τ) atTop
      (𝓝 (∫ t, (Set.Iic |x 0-y 0|).indicator (fun _ => (1:ℝ)) t ∂τ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun m =>
        ((measurable_of_countable (test m x y)).comp (index_measurable m)).aestronglyMeasurable
    · filter_upwards with m
      filter_upwards with t
      unfold g test
      split <;> simp
    · exact integrable_const _
    · exact ht.bounds.mono fun _ h => test_limit x y h.1
  rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one] at hc
  rw [thresholdGas, sub_sub_cancel, Pi.sub_apply]
  apply hc.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact factor_integral ht hm x y

lemma prefix_limit (ht : Thresholds 1 τ) (s : Option ℝ) {ι : Type} [Fintype ι]
    (X : ι → Axis) :
    Tendsto (fun m => prefixWeight m (Mesh.weight τ 0 m) (cutoff m s) (point m ∘ X))
      atTop (𝓝 (if ∀ i, before s (X i) then boltzmann (thresholdGas τ) X else 0)) := by
  have he : ∀ᶠ m : ℕ in atTop, (∀ i, (point m ∘ X) i < cutoff m s) ↔ ∀ i, before s (X i) := by
    have hi : ∀ᶠ m : ℕ in atTop, ∀ i, point m (X i) < cutoff m s ↔ before s (X i) :=
      eventually_all.mpr fun i => cutoff_limit s (X i)
    exact hi.mono fun _ h => forall_congr' h
  split
  next h =>
    unfold boltzmann
    have hc := tendsto_finsetProd (⊤ : SimpleGraph ι).edgeFinset
      (fun e _ => factor_limit ht (X e.out.1) (X e.out.2))
    apply hc.congr'
    filter_upwards [he] with m hm
    rw [prefixWeight, ite_eq_left (hm.mpr h)]
    rfl
  next h =>
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with m hm
    rw [prefixWeight, ite_eq_right (mt hm.mp h)]

end Approx

end
end MayerRatios.Rods
