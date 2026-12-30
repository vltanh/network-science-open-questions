module

public import MayerRatios.Defs

@[expose] public section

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
