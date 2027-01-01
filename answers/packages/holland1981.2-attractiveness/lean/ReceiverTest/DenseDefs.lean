module

public import ReceiverTest.DenseCell

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

open Score

variable {n : ℕ}

abbrev Grid (n : ℕ) := Fin n → Fin n → ℝ

def sh (w : Effects n) (i j : Fin n) := w.1 i + w.2 j

def admissible (fit : Bool) (w : Effects n) := fit = false → w.2 = 0

def small (w : Effects n) (r : ℝ) : Prop := ∀ i j, |sh w i j| ≤ r

def dot (Z : Grid n) (w : Effects n) := ∑ i, ∑ j, Z i j * sh w i j

def total (Z : Grid n) := ∑ i, ∑ j, Z i j

def inSum (Z : Grid n) (j : Fin n) := ∑ i, Z i j

def tiltGrid (x : Fin n → ℝ) (w : Effects n) : Grid n :=
  fun i j => poissonGrad (x i) (sh w i j)

def linGrid (x : Fin n → ℝ) (w : Effects n) : Grid n :=
  fun i j => x i * sh w i j

def meanFit (Z R : Grid n) (fit : Bool) : Prop :=
  ∀ w : Effects n, admissible fit w → dot Z w = dot R w

def poissonValue (x : Fin n → ℝ) (Z : Grid n) (w : Effects n) :=
  2 * (dot Z w - ∑ i, ∑ j, poissonPart (x i) (sh w i j))

def linValue (x : Fin n → ℝ) (Z : Grid n) (w : Effects n) :=
  2 * dot Z w - ∑ i, ∑ j, x i * (sh w i j)^2

/-- The deterministic and random parts of the comparison use the same scale. -/
def radius (n : ℕ) (d : ℝ) := (Real.log n)^2 / Real.sqrt d

structure MarginsOK (x : Fin n → ℝ) (Z : Grid n) (d r : ℝ) : Prop where
  rows : ∀ i, |∑ j, Z i j| ≤ n * x i * r
  cols : ∀ j, |inSum Z j| ≤ d * r
  aggregate : |total Z| ≤ Real.sqrt n * d * r

structure ProxyFits (x : Fin n → ℝ) (Z : Grid n) (r : ℝ)
    (h l : Bool → Effects n) : Prop where
  valid : ∀ f, admissible f (h f)
  validLin : ∀ f, admissible f (l f)
  fit : ∀ f, meanFit Z (tiltGrid x (h f)) f
  fitLin : ∀ f, meanFit Z (linGrid x (l f)) f
  bounded : ∀ f, small (h f) (10*r)
  boundedLin : ∀ f, small (l f) (10*r)
  diff : ∀ f i j, |sh (h f) i j - sh (l f) i j| ≤ 20*r^2

def expectedMut (x : Fin n → ℝ) (b : ℝ) :=
  off (fun i j => muProb (x i) (x j) b) / 2

def linearMut (x : Fin n → ℝ) (b : ℝ) (w : Effects n) :=
  off (fun i j => muSlope (x i) (x j) b (sh w i j) (sh w j i)) / 2

def cubic (x : Fin n → ℝ) (b : ℝ) (w : Effects n) :=
  ∑ e : Pair n, ∑ s : State, weight x b e s * value x b w e s ^ 3

/-- Events used for the likelihood comparison, with the cubic needed only above the cutoff. -/
structure Good (x : Fin n → ℝ) (b : ℝ) (A : Digraph n) (d r : ℝ) : Prop where
  margins : MarginsOK x (centeredArc x b A) d r
  pairs : |mutualCount A - expectedMut x b| ≤ d^2*r^2
  weighted : |∑ j, x j * inSum (centeredArc x b A) j| ≤ d^2*r^2
  mean : |(d/n)*total (centeredArc x b A)| ≤ d^2*r^2
  fit : (n:ℝ)^2 < d^3 → ∀ f : Bool, ∃ w : Effects n, admissible f w ∧
    design x b w = quadraticFit x b f A ∧ small w r ∧
    |linearMut x b w| ≤ d^2*r^2 ∧ |cubic x b w| ≤ Real.sqrt n / Real.log n

end Dense
end ReceiverTest
