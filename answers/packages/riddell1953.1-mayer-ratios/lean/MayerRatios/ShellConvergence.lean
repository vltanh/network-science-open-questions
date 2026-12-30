module

public import MayerRatios.ShellTangent

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Canonical

lemma strict_test {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q)
    {δ : ℝ} (hd : 0 < δ) (hw : ShellBounds N Q δ)
    {u : ℝ} (hu : HasDerivAt (profile δ) (-u) 1) {z a : ℝ}
    (hz : |z| < 1/2) (ha : u * (Real.exp z - 1) < z * a) :
    ∀ᶠ j in atTop, z * (3 * (pressureAt (N j) (Q j) δ - density δ)) < z * a := by
  obtain ⟨K,_,hb⟩ := hw
  have he := (slope_limit hu z K).eventually (gt_mem_nhds
    (show -u * (1 - Real.exp z) < z * a by linarith))
  obtain ⟨h,hh,hb',hp,hm⟩ := (Eventually.and (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin)
    (hb.and ((profile_close hc hd z).and he))).exists
  have h₀ := profile_limit hc (δ := δ) (d := 1) (by norm_num) (by linarith)
  have hlim := (((hp.sub h₀).div_const h).add_const (2*K*|z| * h))
  filter_upwards [hb',hlim.eventually (gt_mem_nhds hm)] with j hj hlt
  obtain ⟨G,hc',hg,ht,he⟩ := hj
  exact (tangent_estimate hc' hg ht he hz hh).trans_lt hlt

lemma tilt {u : ℝ} :
    Tendsto (fun z => u * (Real.exp z - 1) / z) (𝓝[≠] 0) (𝓝 u) := by
  simpa [div_eq_inv_mul,smul_eq_mul,mul_left_comm] using
    (Real.hasDerivAt_exp 0).tendsto_slope_zero.const_mul u

lemma by_tests {J : ℕ → ℝ} {u : ℝ} (test : ∀ z a : ℝ, |z| < 1/2 →
    u * (Real.exp z - 1) < z * a → ∀ᶠ j in atTop, z * J j < z * a) :
    Tendsto J atTop (𝓝 u) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hz := (tilt.mono_left (nhdsLT_le_nhdsNE (0:ℝ))).eventually (lt_mem_nhds ha)
    obtain ⟨z,⟨hl,hr⟩,he⟩ := (Eventually.and (Ioo_mem_nhdsLT (show -(1/2:ℝ) < 0 by norm_num)) hz).exists
    have he' := (lt_div_iff_of_neg hr).mp he
    have h := test z a (abs_lt.mpr ⟨hl,by linarith⟩) (by linarith)
    exact h.mono fun j hj => lt_of_not_ge fun hge => hj.not_ge (mul_le_mul_of_nonpos_left hge hr.le)
  intro a ha
  have hz := (tilt.mono_left (nhdsGT_le_nhdsNE (0:ℝ))).eventually (gt_mem_nhds ha)
  obtain ⟨z,⟨hl,hr⟩,he⟩ := (Eventually.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)) hz).exists
  have he' := (div_lt_iff₀ hl).mp he
  have h := test z a (abs_lt.mpr ⟨by linarith,hr⟩) (by linarith)
  exact h.mono fun j hj => lt_of_mul_lt_mul_left hj hl.le

end Canonical

open Canonical

/-- Derivative convergence at fixed positive excess volume from shell interpolation. -/
theorem canonicalPressureLimit {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q) {δ : ℝ} (hd : 0 < δ)
    (hw : ShellBounds N Q δ) {t : ℝ} (ht : supportsLine (physicalPressure hardCore) t (density δ)) :
    Tendsto (fun j => pressureAt (N j) (Q j) δ) atTop (𝓝 (physicalPressure hardCore t)) := by
  have hder : HasDerivAt (profile δ) (-(3 * (p t - density δ))) 1 := by
    rw [show -(3 * (p t - density δ)) = 3 * (density δ - p t) by ring]
    exact profile_deriv hp hs hd ht
  have h : Tendsto (fun j => 3 * (pressureAt (N j) (Q j) δ - density δ)) atTop
      (𝓝 (3 * (p t - density δ))) :=
    by_tests (fun _ _ hz ha => strict_test hc hd hw hder hz ha)
  have h' := (h.div_const 3).add_const (density δ)
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0),sub_add_cancel] using h'

end
end MayerRatios
