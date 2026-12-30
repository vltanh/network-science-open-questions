module

public import MayerRatios.CutDefs
public import MayerRatios.SwitchPersistent

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- A separation attained by distinct roots at an interior point can be increased. -/
theorem separate (κ : Fluid) (he : same κ s t) (hn : s ≠ t)
    {U : Set ℂ} (ho : IsOpen U) (hu : s ∈ U) :
    ∃ s' ∈ U, ∃ t', same κ s' t' ∧ t.re-s.re < t'.re-s'.re := by
  let ff := fun (x : ℝ) (z : ℂ) => (z + (t-s+x))*κ.β z - z*κ.β (z + (t-s+x))
  have hk : Differentiable ℂ κ.β := fun z => (κ.analytic z).differentiableAt
  have hc : Continuous (fun u : ℝ × ℂ => ff u.1 u.2) := by
    have := hk.continuous
    unfold ff
    fun_prop
  have hd (x : ℝ) : Differentiable ℂ (ff x) := by unfold ff; fun_prop
  have h₀ : ff 0 0 ≠ 0 := by simpa [ff] using sub_ne_zero.mpr (Ne.symm hn)
  have hs : ff 0 s = 0 := by
    simp only [ff,Complex.ofReal_zero,add_zero,add_sub_cancel]
    exact sub_eq_zero.mpr he
  have hv : ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ u ∈ U, ff x u = 0 :=
    (Switch.persistent hc hd h₀ hs ho hu).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,⟨u,hu,hx⟩,hx'⟩ := (hv.and self_mem_nhdsWithin).exists
  refine ⟨u,hu,u+(t-s+x),sub_eq_zero.mp hx,?_⟩
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  linarith [show 0 < x from hx']

end
end MayerRatios.Cut
