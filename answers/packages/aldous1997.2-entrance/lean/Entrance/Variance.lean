module

public import Entrance.JumpRate

/-! Small-time logarithmic rates and the Brownian variance. -/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

theorem atZero : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem positiveTime : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin

theorem gaussianScale_pos {u : ℝ} (hu : 0 < u) (z : ℝ) : 0 < gaussianScale z u :=
  mul_pos (Real.sqrt_pos.mpr hu) (Real.exp_pos _)

theorem normalizes.positive {p : ℝ → ℝ} {z L : ℝ} (hn : normalizes p z L) (hL : 0 < L) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < p u := by
  unfold normalizes at hn
  filter_upwards [positiveTime,hn.eventually_const_lt hL] with u hu h
  exact (div_pos_iff_of_pos_right (gaussianScale_pos hu z)).mp h

theorem normalizes.logRate {p : ℝ → ℝ} {z L : ℝ} (hn : normalizes p z L) (hL : 0 < L) :
    Tendsto (fun u => u * Real.log (p u)) (𝓝[>] 0) (𝓝 (-z/2)) := by
  have hp := hn.positive hL
  unfold normalizes at hn
  have hx : Tendsto (fun u : ℝ => Real.log u * u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := ((atZero.mul (hn.log hL.ne')).add (hx.div_const 2)).add_const (-z/2)
  rw [zero_mul,zero_div,zero_add,zero_add] at h
  apply h.congr'
  filter_upwards [positiveTime,hp] with u hu hp'
  rw [Real.log_div hp'.ne' (gaussianScale_pos hu z).ne',gaussianScale,
    Real.log_mul (Real.sqrt_pos.mpr hu).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_sqrt hu.le]
  field_simp
  ring

private theorem jump_vanishes {s : ℝ} {c : ℕ → ℝ} (hs : 0 < s)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i^3)) :
    Tendsto (fun u => u^2 * jumpRate c (s/u)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun u => s/u) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hs
  have h := ((subquadratic c hc h3).comp ht).const_mul (s^2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [positiveTime] with u hu
  simp only [Function.comp_apply]
  field_simp

private theorem scaled_exponent {s : ℝ} (τ κ K : ℝ) {c : ℕ → ℝ} (hs : 0 < s)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i^3)) :
    Tendsto (fun u => u * (-(s/u) * (s - |τ| * u - κ*u^2/2) +
      κ*(s/u)^2*u/2 + u*jumpRate c (s/u) + u^2*(s/u)*K/2))
      (𝓝[>] 0) (𝓝 (-s^2 + κ*s^2/2)) := by
  let f (u : ℝ) := -s * (s - |τ| * u - κ*u^2/2) + κ*s^2/2 + u^2*s*K/2
  have h : Continuous f := by unfold f; fun_prop
  have he : f 0 = -s^2 + κ*s^2/2 := by unfold f; ring
  have ht := (h.continuousAt.tendsto.comp atZero).add (jump_vanishes hs hc h3)
  rw [he,add_zero] at ht
  apply ht.congr'
  filter_upwards [positiveTime] with u hu
  simp only [Function.comp_apply,f]
  field_simp
  ring

/-- The upper exponential rate and lower Gaussian rate fix the Brownian coefficient. See `thm:variance-rate`. -/
theorem varianceRate (s τ κ K L : ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (hs : 0 < s) (hk : 0 ≤ κ) (hL : 0 < L) (hc : ∀ i, 0 ≤ c i)
    (h3 : Summable (fun i => c i ^ 3)) (hn : normalizes p (s^2) L)
    (hu : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ →
      p u ≤ Real.exp (-θ * (s - |τ| * u - κ*u^2/2) +
        κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*K/2))
    (hl : 0 < κ → ∀ ε : ℝ, 0 < ε → ∃ (g : ℝ → ℝ) (l : ℝ), 0 < l ∧
      normalizes g ((s+ε)^2/κ) l ∧ ∀ᶠ u in 𝓝[>] 0, g u ≤ p u) :
    κ = 1 := by
  have hr := hn.logRate hL
  have he := scaled_exponent τ κ K hs hc h3
  have h1 : 1 ≤ κ := by
    have h := le_of_tendsto_of_tendsto hr he (by
      filter_upwards [hu,hn.positive hL,positiveTime] with u h hpos hu'
      have hh := Real.log_le_log hpos (h (s/u) (by positivity))
      rw [Real.log_exp] at hh
      exact mul_le_mul_of_nonneg_left hh hu'.le)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    linarith
  have hk' : 0 < κ := lt_of_le_of_ne hk (by linarith)
  have h2 : ∀ ε : ℝ, 0 < ε → s^2 * κ ≤ (s+ε)^2 := by
    intro ε hε
    obtain ⟨g,l,hl',hg,hgp⟩ := hl hk' ε hε
    have h := le_of_tendsto_of_tendsto (hg.logRate hl') hr (by
      filter_upwards [positiveTime,hg.positive hl',hgp] with u hu' h1' h2'
      exact mul_le_mul_of_nonneg_left (Real.log_le_log h1' h2') hu'.le)
    rw [← le_div_iff₀ hk']
    linarith
  have h3' := le_of_tendsto_of_tendsto
    (tendsto_const_nhds (x := s^2*κ)) ((atZero.const_add s).pow 2)
    (positiveTime.mono h2)
  apply le_antisymm _ h1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith

end Entrance
