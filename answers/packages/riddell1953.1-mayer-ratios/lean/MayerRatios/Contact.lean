module

public import MayerRatios.Pressure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

-- BEGIN SHARED CONTACT DEFINITIONS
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
-- END SHARED CONTACT DEFINITIONS

end
end MayerRatios
