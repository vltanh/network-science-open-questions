module

public import MayerRatios.Defs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

-- BEGIN SHARED GAS DEFINITIONS
abbrev Space (d : ℕ) := Fin d → ℝ

/-- Absolute Mayer function of a translation-invariant repulsive pair interaction. -/
structure Repulsive {d : ℕ} (f : Space d → ℝ) : Prop where
  meas : Measurable f
  integrable : Integrable f volume
  nonneg : ∀ x, 0 ≤ f x
  le_one : ∀ x, f x ≤ 1
  even : ∀ x, f (-x) = f x
  pos : 0 < ∫ x, f x ∂volume

def mass {d : ℕ} (f : Space d → ℝ) : ℝ := ∫ x, f x ∂volume

/-- A labelled rooted tree. The root is none. Each edge leads from a label to its parent. -/
structure Tree (ι : Type) where
  parent : ι → Option ι
  depth : ι → ℕ
  step : ∀ i, depth i = (parent i).elim 0 depth + 1

namespace Tree

variable {ι : Type} {d : ℕ}

def level (t : Tree ι) (v : Option ι) := v.elim 0 t.depth

abbrev Draw (d : ℕ) := Space d × ℝ

/-- Displacement and independent continuous priority on a nonroot vertex. -/
def draw (f : Space d → ℝ) : Measure (Draw d) :=
  (volume.withDensity (fun u => ENNReal.ofReal (f u / mass f))).prod
    (volume.restrict (Set.Icc (0:ℝ) 1))

def sample (ι : Type) [Fintype ι] (f : Space d → ℝ) : Measure (ι → Draw d) :=
  Measure.pi fun _ => draw f

def climb (t : Tree ι) (z : ι → Draw d) : ℕ → Option ι → Space d
  | 0, _ => 0
  | _+1, none => 0
  | n+1, some i => climb t z n (t.parent i) + (z i).1

/-- Absolute positions determined by the edge displacements. -/
def point (t : Tree ι) (z : ι → Draw d) (i : Option ι) :=
  t.climb z (t.level i) i

def tag (z : ι → Draw d) (i : Option ι) := i.elim 0 (fun j => (z j).2)

/-- Same-level pairs and pairs whose shallower vertex outranks the parent.
A priority tie in one level has measure zero. -/
def pair (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) (i j : ι) : ℝ :=
  if i ≠ j ∧ t.depth i = t.depth j ∧ (z i).2 = (z j).2 then 0
  else if (t.depth i = t.depth j ∧ (z i).2 < (z j).2) ∨
    (t.depth i = t.depth j + 1 ∧ tag z (t.parent i) < (z j).2) then
      1 - f (t.point z (some i) - t.point z (some j))
  else 1

def weight [Fintype ι] (t : Tree ι) (f : Space d → ℝ) (z : ι → Draw d) : ℝ :=
  ∏ i, ∏ j, t.pair f z i j

def integralWeight [Fintype ι] (t : Tree ι) (f : Space d → ℝ) : ℝ :=
  ∫ z, t.weight f z ∂sample ι f

end Tree

/-- The positive rooted Penrose integral divided by the factorial of the nonroot count. -/
def rooted {d : ℕ} (f : Space d → ℝ) (n : ℕ) : ℝ :=
  (∑' t : Tree (Fin n), t.integralWeight f) / n.factorial

/-- Mayer coefficient of the pressure series, in the rooted tree representation. -/
def mayer {d : ℕ} (f : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (-mass f)^n * rooted f n / (n+1 : ℝ)

def growth {d : ℕ} (f : Space d → ℝ) : ℝ :=
  Real.exp (sSup {s : ℝ | ∃ n : ℕ, 0 < n ∧ s = Real.log (rooted f n) / n})

def radius {d : ℕ} (f : Space d → ℝ) : ℝ := (mass f * growth f)⁻¹

-- END SHARED GAS DEFINITIONS

end
end MayerRatios
