module

public import Mathlib.Analysis.Convex.Continuous
public import MayerRatios.Positive
public import MayerRatios.Sphere
public import MayerRatios.Supporting

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Canonical

abbrev p := physicalPressure hardCore

lemma close_pos : 0 < closeDensity := by unfold closeDensity; positivity

lemma interior {δ : ℝ} (hd : 0 < δ) : density δ ∈ Set.Ioo 0 closeDensity := by
  have := close_pos
  exact ⟨div_pos this (by linarith),div_lt_self this (by linarith)⟩

lemma nonneg (t : ℝ) : 0 ≤ p t :=
  ((thermodynamic (by decide) sphereRepulsive).2.1 t).1

lemma continuous : Continuous p := by
  have hc := (thermodynamic (by decide) sphereRepulsive).2.2
  exact continuousOn_univ.mp (hc.continuousOn isOpen_univ)

lemma leading {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) :
    Tendsto (fun t => p t / t) atTop (𝓝 closeDensity) := by
  have hl : Tendsto (fun t => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have ht : Tendsto (fun t => closeDensity *
      ((excess t - 3) * t⁻¹ + 1 - 3 * (Real.log t / t))) atTop (𝓝 closeDensity) := by
    simpa using ((((hp.sub_const 3).mul tendsto_inv_atTop_zero).add_const 1).sub
      (hl.const_mul 3)).const_mul closeDensity
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with t h
  have hc := close_pos
  unfold excess p
  field_simp
  ring

lemma has_support {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) {ρ : ℝ}
    (hr : ρ ∈ Set.Ioo 0 closeDensity) : ∃ t, supportsLine p t ρ := by
  let f := fun t => p t - ρ * t
  have hc : Continuous f := continuous.sub (continuous_const.mul continuous_id)
  have hlim : Tendsto f (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    constructor
    · apply tendsto_atTop_mono' _ _ (tendsto_neg_atBot_atTop.const_mul_atTop hr.1)
      exact Eventually.of_forall fun t => by dsimp [f]; linarith [nonneg t]
    have h : 0 < (closeDensity - ρ)/2 := by linarith [hr.2]
    apply tendsto_atTop_mono' _ _ (tendsto_id.const_mul_atTop h)
    filter_upwards [eventually_gt_atTop 0,(leading hp).eventually
      (lt_mem_nhds (show ρ + (closeDensity-ρ)/2 < closeDensity by linarith [hr.2]))] with t ht hρ
    dsimp [f]
    linarith [(lt_div_iff₀ ht).mp hρ]
  obtain ⟨t,ht⟩ := hc.exists_forall_le hlim
  exact ⟨t,fun u => by have := ht u; dsimp [f] at this; linarith⟩

lemma support_value {t ρ : ℝ} (ht : supportsLine p t ρ) :
    entropyDual p ρ = p t - ρ*t := by
  unfold entropyDual
  apply IsLeast.csInf_eq
  exact ⟨⟨t,rfl⟩,by rintro _ ⟨s,rfl⟩; linarith [ht s]⟩

noncomputable def optimizer (ρ : ℝ) : ℝ :=
  if h : ∃ t, supportsLine p t ρ then Classical.choose h else 0

lemma optimal {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) {ρ : ℝ}
    (hr : ρ ∈ Set.Ioo 0 closeDensity) : supportsLine p (optimizer ρ) ρ := by
  rw [optimizer,dite_eq_left (has_support hp hr)]
  exact Classical.choose_spec (has_support hp hr)

end Canonical

end
end MayerRatios
