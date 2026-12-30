module

public import MayerRatios.PeriodicLimits
public import MayerRatios.VolumeDerivative

@[expose] public section

open MayerRatios
open MayerRatios.Packing

namespace SpherePressureChallenge

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

/-- The hard-sphere interaction satisfies the assumptions. -/
theorem sphereRepulsive : Repulsive hardCore := by
  exact MayerRatios.sphereRepulsive

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by
  exact MayerRatios.thermodynamic hd hf

/-- The lower and upper contact bounds imply the common finite pressure constant. -/
theorem pressureConstant (hc : ContactBounds) :
    ∃ γ : ℝ, Tendsto gain atTop (𝓝 γ) ∧ Tendsto excess atTop (𝓝 γ) := by
  exact MayerRatios.pressureConstant hc

/-- Convergence of the centered pressure controls every supporting slope. -/
theorem supportingLimit {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ ρ, supportsLine (physicalPressure hardCore) t ρ →
      |t * (1 - ρ / closeDensity) - 3| < ε := by
  exact MayerRatios.supportingLimit hp

/-- A positive Lipschitz volume factor determines the finite-system coefficient. -/
theorem pinnedLimit {n : ℕ} (hn : 0 < n) {q : ℝ → ℝ} (hq : RadialVolume n q) :
    Tendsto (coefficient n q) (𝓝[>] 0) (𝓝 (3 * (1 - 1 / (n:ℝ)))) := by
  exact MayerRatios.pinnedLimit hn hq

/-- Derivative convergence at fixed positive excess volume from shell interpolation. -/
theorem canonicalPressureLimit {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q) {δ : ℝ} (hd : 0 < δ)
    (hw : ShellBounds N Q δ) {t : ℝ} (ht : supportsLine (physicalPressure hardCore) t (density δ)) :
    Tendsto (fun j => pressureAt (N j) (Q j) δ) atTop (𝓝 (physicalPressure hardCore t)) := by
  exact MayerRatios.canonicalPressureLimit hp hs hc hd hw ht

/-- At fixed positive excess volume the limiting sequence eventually has a volume derivative. -/
theorem canonicalVolumeDerivative {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q) {δ : ℝ} (hd : 0 < δ)
    (hw : ShellBounds N Q δ) {t : ℝ} (ht : supportsLine (physicalPressure hardCore) t (density δ)) :
    ∀ᶠ j in atTop, HasDerivAt
      (fun V : ℝ => Real.log (Q j (closeDensity / (N j:ℝ) * V - 1)))
      (pressureAt (N j) (Q j) δ) ((N j:ℝ) * (1+δ) / closeDensity) := by
  exact MayerRatios.canonicalVolumeDerivative hp hs hc hd hw ht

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
  exact MayerRatios.periodicLimits hc hs hn A hb hw hv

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
  exact MayerRatios.cubicLimits hc hs hb hw hv

end SpherePressureChallenge
