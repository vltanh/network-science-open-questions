module

public import MayerRatios.Connected
public import MayerRatios.FacingTriples
public import MayerRatios.IslandTest
public import MayerRatios.MatrixFailure
public import MayerRatios.MonotoneMoments
public import MayerRatios.MonotonePressure
public import MayerRatios.Positive
public import MayerRatios.Tridiagonal

@[expose] public section

open MayerRatios

namespace GapMatricesChallenge

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

variable {d : ℕ}

/-- The signed connected graph definition equals the rooted tree definition at every order. -/
theorem graphMayer_eq_mayer {f : Space d → ℝ} (hf : Repulsive f) :
    graphMayer f = mayer f := by
  exact MayerRatios.graphMayer_eq_mayer hf

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by
  exact MayerRatios.thermodynamic hd hf

/-- The positive-activity pressure coincides with the signed Mayer series through its radius. -/
theorem pressureSeries {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ) (ht : Real.exp t ≤ radius f) :
    HasSum (fun n => graphMayer f n * Real.exp t ^ n) (physicalPressure f t) := by
  exact MayerRatios.pressureSeries hd hf t ht

/-- The exact pressure equation for a core of length three and an excluded shell. -/
theorem shellPressure (b : ℝ) (hb : b ∈ Set.Icc (3:ℝ) 6) :
    Repulsive (shell b) ∧ ∀ t : ℝ, let P := physicalPressure (shell b) t
      P = Real.exp t * (Real.exp (-3*P) + Real.exp (-6*P) - Real.exp (-b*P)) := by
  exact MayerRatios.shellPressure b hb

/-- A translation-invariant gas with a negative Hankel direction. -/
theorem negativeSquare :
    Repulsive (shell 4) ∧ ∃ c : Fin 17 → ℝ, hankel (moment (shell 4)) 17 c < 0 := by
  exact MayerRatios.negativeSquare

/-- Symmetric powers cannot represent these moments, even in a real pre-Hilbert space. -/
theorem noSymmetricPowers {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ x y : E, inner ℝ (T x) y = inner ℝ x (T y)) (v : E) :
    ¬ ∀ n : ℕ, moment (shell 4) n = inner ℝ v ((T ^ n) v) := by
  exact MayerRatios.noSymmetricPowers T hT v

/-- The moment integral on a strictly decreasing curve for monotone gap weights. -/
theorem monotoneMoments {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    Repulsive (thresholdGas τ) ∧
    ∃ D : ℝ → ℝ, ContinuousOn D (Set.Icc 0 (Real.pi / a)) ∧
      StrictAntiOn D (Set.Icc 0 (Real.pi / a)) ∧
      D 0 = (radius (thresholdGas τ))⁻¹ ∧ D (Real.pi / a) = 0 ∧
      ∀ n : ℕ, moment (thresholdGas τ) n =
        (∫ y in Set.Icc 0 (Real.pi / a), D y ^ (n+1)) / Real.pi := by
  exact MayerRatios.monotoneMoments ht

/-- All the Hankel tests are strictly positive for nonzero polynomials. -/
theorem monotoneHankel {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ)
    (m : ℕ) (c : Fin m → ℝ) (hc : c ≠ 0) :
    0 < hankel (moment (thresholdGas τ)) m c := by
  exact MayerRatios.monotoneHankel ht m c hc

/-- Orthonormal polynomials give a bounded symmetric tridiagonal representation. -/
theorem monotoneJacobi {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ J, JacobiModel (moment (thresholdGas τ)) (radius (thresholdGas τ))⁻¹ J := by
  exact MayerRatios.monotoneJacobi ht

/-- Analytic continuation of the pressure to the plane cut at the negative activity edge. -/
theorem monotonePressure {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ) :
    ∃ P : ℂ → ℂ,
      AnalyticOnNhd ℂ P {z | z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re} ∧
      (∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ)) ∧
      ∀ z : ℂ, ‖z‖ < radius (thresholdGas τ) →
        HasSum (fun n => (graphMayer (thresholdGas τ) n : ℂ)*z^n) (P z) := by
  exact MayerRatios.monotonePressure ht

/-- Universal real-rootedness is equivalent to log concavity of the gap probabilities. -/
theorem realZeros {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (μ : Measure (Space 1)) [IsFiniteMeasure μ] (z : ℂ),
      (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
        ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0 →
      z.im = 0 ∧ z.re < 0 := by
  exact MayerRatios.realZeros ht

/-- Uniform activity on unions of at most six intervals tests convexity of the gap cost. -/
theorem intervals {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (A : List (ℝ × ℝ)), A.length ≤ 6 → ∀ z : ℂ,
      gasSum (thresholdGas τ) {x | ∃ p ∈ A, x 0 ∈ Set.Ico p.1 p.2} z = 0 →
      z.im = 0 ∧ z.re < 0 := by
  exact MayerRatios.intervals ht

/-- Even without imposing a bound on the entries, the gap example fails. -/
theorem gapNoJacobi (J : ℕ → ℕ → ℝ)
    (hs : ∀ i j, J i j = J j i) (hb : ∀ i j, i+1 < j → J i j = 0) :
    ¬ ∀ n, firstColumn J n 0 = moment (shell 4) n := by
  exact MayerRatios.gapNoJacobi J hs hb

/-- An explicit pair of facing triples detects any failure of midpoint log concavity. -/
theorem sixSiteObstruction {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hf : ¬∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) :
    ∃ x h d t : ℝ, 1 ≤ x ∧ 0 < h ∧ h < 1 ∧ 1 ≤ d ∧ d < 1+h ∧
      0 < τ.real (Set.Iic d) ∧ 0 < t ∧
      let w := t^2 * τ.real (Set.Iic d)
      let A : List (ℝ × ℝ) := [(-d,t),(-h,w),(0,t),(x,t),(x+h,w),(x+d,t)]
      let μ : Measure (Space 1) :=
        (A.map fun p => ENNReal.ofReal p.2 • Measure.dirac (fun _ : Fin 1 => p.1)).sum
      ∃ z : ℂ, 0 < z.im ∧
        (∑' n, (((∫ X : Fin n → Space 1, boltzmann (thresholdGas τ) X
          ∂Measure.pi (fun _ => μ)) / n.factorial : ℝ) : ℂ) * z^n) = 0 := by
  exact MayerRatios.sixSiteObstruction ht hf

end GapMatricesChallenge
