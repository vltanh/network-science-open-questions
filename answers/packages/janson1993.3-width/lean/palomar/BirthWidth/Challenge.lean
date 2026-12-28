module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Determinants for the number of simultaneous complex components

Finite color blocks, triangular determinants and a weighted norm
bound describe the transition kernel. The limit statement assumes
the representation by birth weights and convergence of survival.
Truncation and its leading term use explicit one-step hypotheses.
-/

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

open BirthWidth
open scoped Classical

namespace BirthWidthChallenge

theorem idle {ι : Type} [Fintype ι] (x : ι → ℝ) :
    ∑ i, rate (x i) + (∑ i, ∑ j, if i = j then 0 else x i * x j) = rate (∑ i, x i) := by sorry

theorem quietLimit : Tendsto quiet atTop (𝓝 q) := by sorry

theorem blockStep {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    mass a 0 = 1 ∧ ∀ d : ι → ℕ, 0 < ∑ i, d i →
      rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) * mass a d = step a (mass a) d := by sorry

theorem blockUnique {ι : Type} [Fintype ι] [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (p : (ι → ℕ) → ℝ) (h0 : p 0 = 1)
    (hp : ∀ d : ι → ℕ, 0 < ∑ i, d i →
      rate ((∑ i, a i) + (∑ i, d i : ℕ) - 1) * p d = step a p d) :
    p = mass a := by sorry

theorem flow {ι : Type} [Fintype ι] [LinearOrder ι] (K : Matrix ι ι ℝ) (v w : ι → ℝ)
    (d : ℕ) (hd : 0 < d) (hK : rising K) (hw : w = v + w ᵥ* K) :
    sectionDet K v d = 1 + ∑ i, w i := by sorry

theorem sectionLimit (ι : ℕ → Type) [∀ n, Fintype (ι n)] [∀ n, LinearOrder (ι n)]
    (K : ∀ n, Matrix (ι n) (ι n) ℝ) (v w : ∀ n, ι n → ℝ) (d : ℕ) (hd : 0 < d)
    (hK : ∀ n, rising (K n)) (hw : ∀ n, w n = v n + w n ᵥ* K n)
    (P : ℝ) (hP : Tendsto (fun n => quiet n * (1 + ∑ i, w n i)) atTop (𝓝 P)) :
    Tendsto (fun n => sectionDet (K n) (v n) d) atTop (𝓝 (P/q)) := by sorry

theorem weightedSchur {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ) (ν f : ι → ℝ) (A : ℝ)
    (hK : ∀ i j, 0 ≤ K i j) (hν : ∀ i, 0 ≤ ν i) (hA : 0 ≤ A)
    (hr : ∀ i, ∑ j, K i j ≤ A) (hc : ∀ j, ∑ i, ν i * K i j ≤ ν j) :
    ∑ i, ν i * (K *ᵥ f) i ^ 2 ≤ A * ∑ i, ν i * f i ^ 2 := by sorry

theorem factorialBound (k m : ℕ) :
    factorialMass k m ≤ 3^k * (m.factorial : ℝ) := by sorry

theorem scaleDelta (l n : ℕ) (hn : l ≤ n) :
    scale l n - scale l (n+1) = l * ((n-l).factorial : ℝ) / (n+1).factorial := by sorry

theorem scaleLimit (l : ℕ) :
    Tendsto (fun n : ℕ => scale l n * (n : ℝ)^l) atTop (𝓝 1) := by sorry

theorem truncate (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (hS : ∀ n, l ≤ n → S n - S (n+1) ≤
      3^(l-1) * ((n-l).factorial : ℝ) / (l.factorial * 6^l * ((n+1).factorial : ℝ))) :
    ∀ n, l ≤ n → S n - P ≤ envelope l * scale l n := by sorry

theorem sharp (l : ℕ) (hl : 0 < l) (S : ℕ → ℝ) (P C : ℝ) (hP : Tendsto S atTop (𝓝 P))
    (hS : Tendsto (fun n => (S n - S (n+1)) / (scale l n - scale l (n+1))) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (S n - P) * (n : ℝ)^l) atTop (𝓝 C) := by sorry

end BirthWidthChallenge
