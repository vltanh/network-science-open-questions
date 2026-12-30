module

public import MayerRatios.ContactLimit
public import MayerRatios.FreeVolume
public import MayerRatios.Radial
public import MayerRatios.ShellConvergence

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

open Canonical

/-- Iterated limits for periodic cells under the geometric and ensemble estimates. -/
theorem periodicLimits (hc : ContactBounds)
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} (hn : Tendsto N atTop atTop) (A : ℕ → Lattice)
    (hb : CanonicalLimit N (fun j => periodicIntegral (N j) (A j)))
    (hw : ∀ δ : ℝ, 0 < δ → ShellBounds N (fun j => periodicIntegral (N j) (A j)) δ)
    (hv : ∀ᶠ j in atTop, RadialVolume (N j) (periodicIntegral (N j) (A j))) :
    let E := fun j => coefficient (N j) (periodicIntegral (N j) (A j))
    (∀ᶠ j in atTop, Tendsto (E j) (𝓝[>] 0) (𝓝 (3 * (1 - 1 / (N j:ℝ))))) ∧
    Tendsto (fun j => 3 * (1 - 1 / (N j:ℝ))) atTop (𝓝 3) ∧
    ∃ B : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → Tendsto (fun j => E j δ) atTop (𝓝 (B δ))) ∧
      Tendsto B (𝓝[>] 0) (𝓝 3) := by
  obtain ⟨γ,_,hp⟩ := pressureConstant hc
  refine ⟨?_,?_,fun δ => δ / closeDensity * p (optimizer (density δ)),?_,free_volume hp⟩
  · filter_upwards [hn.eventually (eventually_gt_atTop 0),hv] with j hm hq
    exact pinnedLimit hm hq
  · have h : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    simpa [one_div] using ((tendsto_inv_atTop_zero.comp h).const_sub 1).const_mul 3
  intro δ hd
  exact (canonicalPressureLimit hp hs hb hd (hw δ hd) (optimal hp (interior hd))).const_mul _

/-- The compatible cubic case, indexed by the number of conventional cells per side. -/
theorem cubicLimits (hc : ContactBounds)
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    (hb : CanonicalLimit (fun m => 4*m^3) (fun m => periodicIntegral (4*m^3) (cubicPeriods m)))
    (hw : ∀ δ : ℝ, 0 < δ →
      ShellBounds (fun m => 4*m^3) (fun m => periodicIntegral (4*m^3) (cubicPeriods m)) δ)
    (hv : ∀ᶠ m : ℕ in atTop, RadialVolume (4*m^3) (periodicIntegral (4*m^3) (cubicPeriods m))) :
    let E := fun m => coefficient (4*m^3) (periodicIntegral (4*m^3) (cubicPeriods m))
    (∀ᶠ m in atTop, Tendsto (E m) (𝓝[>] 0) (𝓝 (3 * (1 - 1 / ((4*m^3:ℕ):ℝ))))) ∧
    Tendsto (fun m : ℕ => 3 * (1 - 1 / ((4*m^3:ℕ):ℝ))) atTop (𝓝 3) ∧
    ∃ B : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → Tendsto (fun m => E m δ) atTop (𝓝 (B δ))) ∧
      Tendsto B (𝓝[>] 0) (𝓝 3) := by
  apply periodicLimits hc hs (N := fun m => 4*m^3) _ cubicPeriods hb hw hv
  exact tendsto_atTop_mono (fun m => by
    have h : m ≤ m^3 := Nat.le_self_pow (by decide) _
    change m ≤ 4*m^3
    omega) tendsto_id

end
end MayerRatios
