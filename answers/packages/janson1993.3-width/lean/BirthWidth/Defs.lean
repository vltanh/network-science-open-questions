module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Filter Function Real Topology Matrix
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace BirthWidth

def alpha : ℝ := 5/36

def q : ℝ := 5*π/18

def rate (x : ℝ) : ℝ := x*(x+1)

/-- Probability of no further births through the decision at excess N. -/
def quiet (N : ℕ) : ℝ :=
  ∏ j ∈ range N, rate (j+1 : ℝ) / (rate (j+1 : ℝ) + alpha)

/-- Products of successive growth weights divided by a factorial. -/
def block (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => block a j * rate (a+j) / (j+1 : ℝ)

def lower {ι : Type} (d : ι → ℕ) (i : ι) : ι → ℕ :=
  fun j => if j = i then d j - 1 else d j

def mass {ι : Type} [Fintype ι] (a : ι → ℝ) (d : ι → ℕ) : ℝ :=
  (∏ i, block (a i) (d i)) / block (∑ i, a i) (∑ i, d i)

def step {ι : Type} [Fintype ι] (a : ι → ℝ) (p : (ι → ℕ) → ℝ) (d : ι → ℕ) : ℝ :=
  ∑ i, if d i = 0 then 0 else rate (a i + d i - 1) * p (lower d i)

def rising {ι : Type} [LinearOrder ι] (K : Matrix ι ι ℝ) : Prop :=
  ∀ i j, j ≤ i → K i j = 0

/-- Sum of powers with exponents strictly below d. -/
def powerSum {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (d : ℕ) :
    Matrix ι ι ℝ := ∑ j ∈ range d, K^j

/-- Finite section of the determinant grouped in batches of d births. -/
def sectionDet {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (v : ι → ℝ)
    (d : ℕ) : ℝ :=
  det (1 - K^d + vecMulVec (fun _ => 1) (v ᵥ* powerSum K d))

/-- Sum of products of factorials over compositions into k+1 nonnegative parts. -/
def factorialMass : ℕ → ℕ → ℝ
  | 0, m => m.factorial
  | k+1, m => ∑ j ∈ range (m+1), (j.factorial : ℝ) * factorialMass k (m-j)

def scale (l n : ℕ) : ℝ := ((n-l).factorial : ℝ) / n.factorial

def envelope (l : ℕ) : ℝ :=
  (3 : ℝ)^(l-1) / (l * (l.factorial : ℝ) * 6^l)

end BirthWidth
-- END SHARED DEFINITIONS
