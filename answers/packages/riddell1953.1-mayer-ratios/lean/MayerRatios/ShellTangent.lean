module

public import Mathlib.Analysis.Convex.Deriv
public import MayerRatios.DiameterProfile

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Canonical

lemma tangent {G : ℝ → ℝ} (hc : ConvexOn ℝ (Set.Ioo (-(1/2:ℝ)) (1/2)) G)
    (hd : DifferentiableAt ℝ G 0) {z : ℝ} (hz : |z| < 1/2) :
    z * deriv G 0 ≤ G z - G 0 := by
  have h₀ : (0:ℝ) ∈ Set.Ioo (-(1/2:ℝ)) (1/2) := by constructor <;> norm_num
  have hx : z ∈ Set.Ioo (-(1/2:ℝ)) (1/2) := abs_lt.mp hz
  rcases lt_trichotomy z 0 with hn|he|hp
  · have h := hc.slope_le_of_hasDerivAt hx h₀ hn hd.hasDerivAt
    rw [slope_def_field,div_le_iff₀ (by linarith)] at h
    linarith
  · simp [he]
  have h := hc.le_slope_of_hasDerivAt h₀ hx hp hd.hasDerivAt
  rw [slope_def_field,sub_zero,le_div_iff₀ hp] at h
  simpa [mul_comm] using h

lemma tangent_estimate {G D : ℝ → ℝ} {h K z I : ℝ}
    (hc : ConvexOn ℝ (Set.Ioo (-(1/2:ℝ)) (1/2)) G) (hd : DifferentiableAt ℝ G 0)
    (ht : |deriv G 0 - h*I| ≤ K * h^2)
    (he : ∀ u : ℝ, |u| < 1/2 → |G u - D (1 + (1 - Real.exp u) * h)| ≤ K * |u| * h^2)
    (hz : |z| < 1/2) (hh : 0 < h) :
    z * I ≤ (D (1 + (1 - Real.exp z)*h) - D 1) / h + 2*K*|z| * h := by
  have heq : G 0 = D 1 := by
    simpa [sub_eq_zero] using he 0 (by norm_num)
  have h₀ := tangent hc hd hz
  rw [heq] at h₀
  have h₁ := (abs_le.mp (he z hz)).2
  have h₂ : z * (h*I - deriv G 0) ≤ |z| * (K*h^2) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg z)
  rw [← sub_le_iff_le_add,le_div_iff₀ hh]
  linarith

lemma slope_limit {U : ℝ → ℝ} {a : ℝ} (ha : HasDerivAt U a 1) (z K : ℝ) :
    Tendsto (fun h => (U (1 + (1 - Real.exp z)*h) - U 1) / h + 2*K*|z| * h)
      (𝓝[>] (0:ℝ)) (𝓝 (a * (1 - Real.exp z))) := by
  have h₁ := ((hasDerivAt_id' (0:ℝ)).const_mul (1 - Real.exp z)).const_add 1
  have h₂ : HasDerivAt U a (1 + (1 - Real.exp z) * 0) := by simpa
  have h₃ := ((h₂.comp 0 h₁).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0))
  have h₄ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def,smul_eq_mul,div_eq_inv_mul] using
    h₃.add (h₄.const_mul (2*K*|z|))

end Canonical

end
end MayerRatios
