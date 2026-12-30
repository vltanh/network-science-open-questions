module

public import MayerRatios.DualDerivative

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Canonical

def profile (δ d : ℝ) := 3 * density δ * Real.log d +
  entropyDual p (density δ * d^3) / d^3

lemma profile_deriv {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ p) {δ t : ℝ} (hd : 0 < δ)
    (ht : supportsLine p t (density δ)) :
    HasDerivAt (profile δ) (3 * (density δ - p t)) 1 := by
  have h₁ : HasDerivAt (fun x : ℝ => x^3) 3 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).fun_pow 3
  have h₂ := h₁.const_mul (density δ)
  have h₃ : HasDerivAt (entropyDual p) (-t) (density δ * (1:ℝ)^3) := by
    simpa using entropy_deriv hp hs (interior hd) ht
  have h₄ := ((h₃.comp 1 h₂).fun_div h₁ (by norm_num))
  have h := ((Real.hasDerivAt_log one_ne_zero).const_mul (3*density δ)).add h₄
  simp only [Function.comp_apply,one_pow,mul_one,inv_one,div_one,support_value ht] at h
  convert h using 1
  · rfl
  ring

lemma profile_limit {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q)
    {δ d : ℝ} (hd : 0 < d) (hl : d^3 < 1 + δ) :
    Tendsto (fun j => diameterProfile (N j) (Q j) δ d) atTop (𝓝 (profile δ d)) := by
  have hpos : 0 < (1+δ)/d^3 - 1 := sub_pos.mpr ((one_lt_div (by positivity)).mpr hl)
  have he : density ((1+δ)/d^3 - 1) = density δ * d^3 := by
    unfold density
    rw [add_sub_cancel,div_div_eq_mul_div]
    ring
  have ht := hc _ hpos
  rw [he] at ht
  apply ((ht.div_const (d^3)).const_add (3 * density δ * Real.log d)).congr'
  filter_upwards with j
  dsimp [diameterProfile]
  rw [mul_div_right_comm,div_right_comm,mul_div_cancel_right₀ _ (by positivity)]

lemma profile_close {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q)
    {δ : ℝ} (hd : 0 < δ) (z : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      Tendsto (fun j => diameterProfile (N j) (Q j) δ (1 + (1 - Real.exp z)*h))
      atTop (𝓝 (profile δ (1 + (1 - Real.exp z)*h))) := by
  have hh : Tendsto (fun h => 1 + (1 - Real.exp z)*h) (𝓝[>] 0) (𝓝 1) := by
    have hz : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hz.const_mul (1 - Real.exp z)).const_add 1
  filter_upwards [hh.eventually (lt_mem_nhds zero_lt_one),
    (hh.pow 3).eventually (gt_mem_nhds (show (1:ℝ)^3 < 1+δ by linarith))] with h ha hb
  exact profile_limit hc ha hb

end Canonical

end
end MayerRatios
