module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic

@[expose] public section

/-!
# High-activity pressure and the order of limits for hard spheres
-/

-- BEGIN SHARED DEFINITIONS
namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

open Finset MeasureTheory

abbrev Space (d : ℕ) := Fin d → ℝ

/-- Absolute Mayer function of a translation-invariant repulsive pair interaction. -/
structure Repulsive {d : ℕ} (f : Space d → ℝ) : Prop where
  meas : Measurable f
  integrable : Integrable f volume
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  even : ∀ x, f (-x) = f x
  pos : 0 < ∫ x, f x ∂volume

variable {d : ℕ} {ι : Type}

/-- All pairs of distinct particles carry the physical Boltzmann factor. -/
def boltzmann [Fintype ι] (f : Space d → ℝ) (x : ι → Space d) :=
  ∏ e ∈ (⊤ : SimpleGraph ι).edgeFinset, (1 - f (x e.out.1 - x e.out.2))

def inside [Fintype ι] (D : Set (Space d)) (x : ι → Space d) : ℝ :=
  ∏ j, D.indicator (fun _ => (1:ℝ)) (x j)

/-- The grand partition coefficients in a finite region. -/
def gasCoeff (f : Space d → ℝ) (D : Set (Space d)) (n : ℕ) :=
  (∫ x : Fin n → Space d, inside D x * boltzmann f x) / n.factorial

/-- Cubes with side length N, based at the origin. -/
def cube (d N : ℕ) : Set (Space d) := Set.Icc 0 (fun _ => (N:ℝ))

/-- The real grand partition function at activity exp(t). -/
def realPartition (f : Space d → ℝ) (D : Set (Space d)) (t : ℝ) :=
  ∑' n, gasCoeff f D n * Real.exp t ^ n

def logPartition (f : Space d → ℝ) (D : Set (Space d)) (t : ℝ) :=
  Real.log (realPartition f D t)

def boxPressure (f : Space d → ℝ) (N : ℕ) (t : ℝ) :=
  logPartition f (cube d N) t / (N:ℝ)^d

/-- Pressure as the infimum over cubes of positive integer side length. -/
def physicalPressure (f : Space d → ℝ) (t : ℝ) :=
  sInf {v | ∃ N : ℕ, 0 < N ∧ v = boxPressure f N t}

/-- Exclusion of pairs at Euclidean distance less than one. -/
def hardCore (x : Space 3) : ℝ := if (∑ j, (x j)^2) < 1 then 1 else 0

/-- Number density at close packing of spheres of unit diameter. -/
def closeDensity := Real.sqrt 2

def supportsLine (p : ℝ → ℝ) (t ρ : ℝ) := ∀ s : ℝ, p t + (s-t)*ρ ≤ p s

def entropyDual (p : ℝ → ℝ) (ρ : ℝ) := sInf {y | ∃ t : ℝ, y = p t - ρ*t}

namespace Packing

def basal : Space 3 := ![1,0,0]
def second : Space 3 := ![1/2,Real.sqrt 3 / 2,0]
def up : Space 3 := ![0,0,Real.sqrt (2/3)]

abbrev Cell (k : ℕ) := Fin (k^2) × Fin (k^2) × Fin k
def pin {k : ℕ} (j : Cell k) := j.1.val = 0 ∧ j.2.1.val = 0 ∧ j.2.2.val = 0
abbrev Free (k : ℕ) := {i : Cell k // ¬pin i}

/-- Cumulative horizontal shift for a word of layer signs. -/
def point {k : ℕ} (w : Fin k → ℤ) (j : Cell k) : Space 3 :=
  (j.1.val : ℝ) • basal + (j.2.1.val : ℝ) • second + (j.2.2.val : ℝ) • up +
  ((∑ l : Fin k, if l < j.2.2 then (w l : ℝ) else 0)/3) • (basal + second)

def vector {k : ℕ} (w : Fin k → ℤ) (i j : Cell k) (a b c : ℤ) :=
  point w j - point w i + ((a:ℝ)*k^2) • basal + ((b:ℝ)*k^2) • second + ((c:ℝ)*k) • up

def field {k : ℕ} (Y : Free k → Space 3) (j : Cell k) :=
  if h : pin j then 0 else Y ⟨j,h⟩

/-- Linearized contact constraints on the pinned torus. -/
def poly {k : ℕ} (w : Fin k → ℤ) (u : ℝ) : Set (Free k → Space 3) :=
  {Y | ∀ i j : Cell k, ∀ a b c : ℤ, let r := vector w i j a b c
    (∑ l, (r l)^2) = 1 → 0 ≤ (if r 2 = 0 then u else 2-u) +
      ∑ l, r l * (field Y j l - field Y i l)}

def gain (k : ℕ) :=
  Real.log (sSup {v : ℝ | ∃ w : Fin k → ℤ, (∀ i, |w i| = 1) ∧ 3 ∣ ∑ i, w i ∧
    ∃ u ∈ Set.Icc (0:ℝ) 2, v = volume.real (poly w u)}) / (k:ℝ)^5

def excess (t : ℝ) := physicalPressure hardCore t / closeDensity - t + 3*Real.log t + 3

end Packing

end
end MayerRatios

namespace MayerRatios.Packing

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

/-- Scale of the blocks in the geometric upper bound. -/
def blockSize (t : ℝ) := ⌊t ^ (1/27:ℝ)⌋₊

def boundaryCost (C : ℝ) (k : ℕ) := C * (Real.log k)^2 / k

/-- Bounded contact volumes, fixed-block packing and the growing-block cover. -/
def ContactBounds : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ᶠ k in atTop, gain k ≤ C ∧ ∀ᶠ t in atTop, gain k - boundaryCost C k ≤ excess t) ∧
    ∀ᶠ t in atTop, excess t ≤ gain (blockSize t) + boundaryCost C (blockSize t)

/-- Density at relative excess volume δ. -/
def density (δ : ℝ) := closeDensity / (1 + δ)

/-- Volume derivative of the logarithm of the canonical integral, in the variable δ. -/
def pressureAt (n : ℕ) (q : ℝ → ℝ) (δ : ℝ) :=
  closeDensity / n * deriv (Real.log ∘ q) δ

def coefficient (n : ℕ) (q : ℝ → ℝ) (δ : ℝ) := δ / closeDensity * pressureAt n q δ

/-- Diameter change at fixed volume, expressed by homothetic rescaling. -/
def diameterProfile (n : ℕ) (q : ℝ → ℝ) (δ d : ℝ) :=
  3 * density δ * Real.log d + density δ / n * Real.log (q ((1+δ)/d^3 - 1))

/-- The radial volume near the pinned maximizers has a positive Lipschitz factor. -/
def RadialVolume (n : ℕ) (q : ℝ → ℝ) : Prop :=
  ∃ (H : ℝ → ℝ) (b c L : ℝ), 0 < b ∧ 0 < c ∧ 0 < L ∧
    (∀ δ ∈ Set.Ioo 0 b, c ≤ H δ ∧ DifferentiableAt ℝ H δ ∧ q δ = δ^(3*(n-1)) * H δ) ∧
    ∀ x ∈ Set.Ioo 0 b, ∀ y ∈ Set.Ioo 0 b, |H x - H y| ≤ L * |x-y|

/-- Canonical free energy per unit volume in the thermodynamic limit. -/
def CanonicalLimit (N : ℕ → ℕ) (Q : ℕ → ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → Tendsto (fun j => density δ / N j * Real.log (Q j δ)) atTop
    (𝓝 (entropyDual (physicalPressure hardCore) (density δ)))

/-- Shell interpolation and its tangent estimate at zero tilt.
The constants may depend on the prescribed excess volume. -/
def ShellBounds (N : ℕ → ℕ) (Q : ℕ → ℝ → ℝ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop, ∃ G : ℝ → ℝ,
    ConvexOn ℝ (Set.Ioo (-(1/2:ℝ)) (1/2)) G ∧ DifferentiableAt ℝ G 0 ∧
    |deriv G 0 - h * (3 * (pressureAt (N j) (Q j) δ - density δ))| ≤ K * h^2 ∧
    ∀ z : ℝ, |z| < 1/2 →
      |G z - diameterProfile (N j) (Q j) δ (1 + (1 - Real.exp z) * h)| ≤ K * |z| * h^2

/-- Period vectors in the reference cell of volume n / closeDensity. -/
abbrev Lattice := Fin 3 → Space 3

/-- Fractional coordinates and all period images for the distance test.
Cubing the squared length clears the dilation factor (1 + δ)^(2/3). -/
def separated (A : Lattice) (δ : ℝ) (x y : Space 3) : Prop :=
  ∀ u : Fin 3 → ℤ, 1 ≤ (1 + δ)^2 * (∑ i, (∑ j, A j i * (x j - y j + u j))^2)^3

/-- Canonical integral of unit hard spheres, with labels divided out. -/
def periodicIntegral (n : ℕ) (A : Lattice) (δ : ℝ) :=
  ((n:ℝ) * (1+δ) / closeDensity)^n / n.factorial *
    volume.real {X : Fin n → Space 3 | (∀ i j, X i j ∈ Set.Ico 0 1) ∧
      ∀ i j, i ≠ j → separated A δ (X i) (X j)}

/-- Reference periods of the compatible cubic cell. -/
def cubicPeriods (m : ℕ) : Lattice := fun i j =>
  if i = j then m * Real.sqrt 2 else 0

end
end MayerRatios.Packing
-- END SHARED DEFINITIONS

open MayerRatios
open MayerRatios.Packing

namespace SpherePressureChallenge

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

/-- The hard-sphere interaction satisfies the assumptions. -/
theorem sphereRepulsive : Repulsive hardCore := by sorry

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by sorry

/-- The lower and upper contact bounds imply the common finite pressure constant. -/
theorem pressureConstant (hc : ContactBounds) :
    ∃ γ : ℝ, Tendsto gain atTop (𝓝 γ) ∧ Tendsto excess atTop (𝓝 γ) := by sorry

/-- Convergence of the centered pressure controls every supporting slope. -/
theorem supportingLimit {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ ρ, supportsLine (physicalPressure hardCore) t ρ →
      |t * (1 - ρ / closeDensity) - 3| < ε := by sorry

/-- A positive Lipschitz volume factor determines the finite-system coefficient. -/
theorem pinnedLimit {n : ℕ} (hn : 0 < n) {q : ℝ → ℝ} (hq : RadialVolume n q) :
    Tendsto (coefficient n q) (𝓝[>] 0) (𝓝 (3 * (1 - 1 / (n:ℝ)))) := by sorry

/-- Derivative convergence at fixed positive excess volume from shell interpolation. -/
theorem canonicalPressureLimit {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q) {δ : ℝ} (hd : 0 < δ)
    (hw : ShellBounds N Q δ) {t : ℝ} (ht : supportsLine (physicalPressure hardCore) t (density δ)) :
    Tendsto (fun j => pressureAt (N j) (Q j) δ) atTop (𝓝 (physicalPressure hardCore t)) := by sorry

/-- At fixed positive excess volume the limiting sequence eventually has a volume derivative. -/
theorem canonicalVolumeDerivative {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ))
    (hs : StrictConvexOn ℝ Set.univ (physicalPressure hardCore))
    {N : ℕ → ℕ} {Q : ℕ → ℝ → ℝ} (hc : CanonicalLimit N Q) {δ : ℝ} (hd : 0 < δ)
    (hw : ShellBounds N Q δ) {t : ℝ} (ht : supportsLine (physicalPressure hardCore) t (density δ)) :
    ∀ᶠ j in atTop, HasDerivAt
      (fun V : ℝ => Real.log (Q j (closeDensity / (N j:ℝ) * V - 1)))
      (pressureAt (N j) (Q j) δ) ((N j:ℝ) * (1+δ) / closeDensity) := by sorry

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
      Tendsto B (𝓝[>] 0) (𝓝 3) := by sorry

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
      Tendsto B (𝓝[>] 0) (𝓝 3) := by sorry

end SpherePressureChallenge
