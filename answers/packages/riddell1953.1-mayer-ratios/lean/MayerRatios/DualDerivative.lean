module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import MayerRatios.DualPressure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Canonical

private lemma strict_support {t ρ : ℝ} (hs : StrictConvexOn ℝ Set.univ p)
    (ht : supportsLine p t ρ) {s : ℝ} (hne : s ≠ t) :
    p t + (s-t)*ρ < p s := by
  have h := hs.2 (Set.mem_univ s) (Set.mem_univ t) hne (show 0 < (1/2:ℝ) by norm_num)
    (show 0 < (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  linarith [ht (1/2*s + 1/2*t)]

lemma optimizer_tendsto {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ p) {ρ t : ℝ} (hr : ρ ∈ Set.Ioo 0 closeDensity)
    (ht : supportsLine p t ρ) : Tendsto optimizer (𝓝 ρ) (𝓝 t) := by
  have gap (s : ℝ) (hne : s ≠ t) :
      ∀ᶠ r in 𝓝 ρ, p t + (s-t)*r < p s := by
    have hc : ContinuousAt (fun r => p t + (s-t)*r) ρ := by fun_prop
    exact hc.eventually (gt_mem_nhds (strict_support hs ht hne))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [gap a ha.ne,isOpen_Ioo.mem_nhds hr] with r h hρ
    by_contra! hb
    have hu := lt_of_le_of_lt hb ha
    have hh := hs.convexOn.secant_mono (Set.mem_univ t) (Set.mem_univ (optimizer r))
      (Set.mem_univ a) hu.ne ha.ne hb
    have hc : r ≤ (p (optimizer r) - p t)/(optimizer r - t) := by
      rw [le_div_iff_of_neg (by linarith)]
      linarith [optimal hp hρ t]
    linarith [(le_div_iff_of_neg (by linarith : a-t < 0)).mp (hc.trans hh)]
  intro a ha
  filter_upwards [gap a ha.ne',isOpen_Ioo.mem_nhds hr] with r h hρ
  by_contra! hb
  have hu := lt_of_lt_of_le ha hb
  have hh := hs.convexOn.secant_mono (Set.mem_univ t) (Set.mem_univ a)
    (Set.mem_univ (optimizer r)) ha.ne' hu.ne' hb
  have hc : (p (optimizer r) - p t)/(optimizer r - t) ≤ r := by
    rw [div_le_iff₀ (by linarith)]
    linarith [optimal hp hρ t]
  linarith [(div_le_iff₀ (by linarith : 0 < a-t)).mp (hh.trans hc)]

lemma entropy_deriv {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ p) {ρ t : ℝ} (hr : ρ ∈ Set.Ioo 0 closeDensity)
    (ht : supportsLine p t ρ) : HasDerivAt (entropyDual p) (-t) ρ := by
  have htend : Tendsto (fun h : ℝ => ρ + h) (𝓝[≠] (0:ℝ)) (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).add
      (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,htend.eventually (isOpen_Ioo.mem_nhds hr),
    ((optimizer_tendsto hp hs hr ht).comp htend).eventually (Metric.ball_mem_nhds _ hε)]
    with h hn hh hdist
  have hu := optimal hp hh
  let u := optimizer (ρ+h)
  have hb : |u - t| < ε := by simpa [Function.comp_def,Real.dist_eq,u] using hdist
  have he : h ≠ 0 := hn
  have h₁ : entropyDual p (ρ+h) - entropyDual p ρ + t*h ≤ 0 := by
    rw [support_value hu,support_value ht]
    linarith [hu t]
  have h₂ : (t-u)*h ≤ entropyDual p (ρ+h) - entropyDual p ρ + t*h := by
    rw [support_value hu,support_value ht]
    unfold u
    linarith [ht (optimizer (ρ+h))]
  rw [Real.dist_eq,smul_eq_mul,sub_neg_eq_add,
    show h⁻¹ * (entropyDual p (ρ+h) - entropyDual p ρ) + t =
      h⁻¹ * (entropyDual p (ρ+h) - entropyDual p ρ + t*h) by field_simp,
    abs_mul,abs_inv,inv_mul_lt_iff₀ (abs_pos.mpr he),abs_of_nonpos h₁]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hb (abs_pos.mpr he))
  rw [← abs_mul]
  exact le_trans (by linarith only [h₂] : _ ≤ h*(u-t)) (le_abs_self _)

end Canonical

end
end MayerRatios
