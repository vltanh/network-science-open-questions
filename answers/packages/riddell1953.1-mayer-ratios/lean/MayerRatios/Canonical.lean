module

public import MayerRatios.GasDefs

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

open Finset MeasureTheory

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

def scale (t : ℝ) := ⌊t ^ (1/10:ℝ)⌋₊
def slopeError (t : ℝ) := Real.log t / t ^ (1/20:ℝ)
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
