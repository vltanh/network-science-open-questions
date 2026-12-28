module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Stochastic bounds for the degree of a specified root

The parent-map polynomial has a determinant formula. The trace of its
Schur complement bounds the sum of the nonnegative factor parameters.
Balancing the parameters gives a sharp binomial comparison and a
quantitative Poisson bound at a specified vertex.
-/

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TreeDegrees

abbrev Neighbors (a : ℕ) := Fin (a + 1)
abbrev V (a b : ℕ) := Neighbors a ⊕ Fin b
abbrev Parents (a b : ℕ) := V a b → Option (V a b)

/-- The root has a unit edge to each left vertex and no other edges.
Weights between nonroot vertices form a symmetric matrix. -/
structure Network (a b : ℕ) where
  w : Matrix (V a b) (V a b) ℝ
  symm : ∀ i j, w i j = w j i
  loopless : ∀ i, w i i = 0
  nonneg : ∀ i j, 0 ≤ w i j

/-- Every nonempty set has a parent edge leaving it. The root is none. -/
def Rooted {a b : ℕ} (f : Parents a b) : Prop :=
  ∀ S : Finset (V a b), S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, f i ≠ some j

def mark {a b : ℕ} (i : V a b) : ℝ := Sum.elim (fun _ => 1) (fun _ => 0) i

def arc {a b : ℕ} (G : Network a b) (i : V a b) : Option (V a b) → ℝ[X]
  | none => C (mark i) * X
  | some j => C (G.w i j)

/-- Each oriented tree contributes its weight times X to the power of its root degree. -/
def trees {a b : ℕ} (G : Network a b) : ℝ[X] :=
  ∑ f : Parents a b, if Rooted f then ∏ i, arc G i (f i) else 0

def lap {a b : ℕ} (G : Network a b) : Matrix (V a b) (V a b) ℝ :=
  diagonal (fun i => ∑ j, G.w i j) - G.w

def grounded {a b : ℕ} (G : Network a b) (x : ℝ) : Matrix (V a b) (V a b) ℝ :=
  lap G + diagonal (fun i => mark i * x)

/-- Total weighted degree of the neighbors after deleting the root. -/
def budget {a b : ℕ} (G : Network a b) : ℝ :=
  ∑ i : Neighbors a, ∑ j, G.w (Sum.inl i) j

def cdf (F : ℝ[X]) (k : ℕ) : ℝ :=
  (∑ j ∈ range (k + 1), F.coeff j) / F.eval 1

def bin (n : ℕ) (d : ℝ) : ℝ[X] := (X + C d) ^ n

def poisson (k : ℕ) : ℝ :=
  Real.exp (-1) * ∑ j ∈ range (k + 1), 1 / (j.factorial : ℝ)

/-- All vertices other than the root are neighbors, joined in a clique. -/
def complete (a : ℕ) : Network a 0 where
  w := Matrix.of fun i j => if i = j then 0 else 1
  symm := by intro i j; exact if_congr eq_comm rfl rfl
  loopless := by intro i; simp
  nonneg := by intro i j; simp only [of_apply]; split <;> norm_num

end TreeDegrees
-- END SHARED DEFINITIONS

open TreeDegrees

namespace TreeDegreesChallenge

theorem matrixTree (a b : ℕ) (G : Network a b) (x : ℝ) :
    (trees G).eval x = (grounded G x).det := by sorry

theorem factors (a b : ℕ) (G : Network a b) (ht : 0 < (trees G).eval 1) :
    ∃ (c : ℝ) (μ : Neighbors a → ℝ) (j : Neighbors a),
      0 < c ∧ (∀ i, 0 ≤ μ i) ∧ μ j = 0 ∧ (∑ i, μ i) ≤ budget G ∧
      trees G = C c * ∏ i, (X + C (μ i)) := by sorry

theorem smoothing (a : ℕ) (S : Finset (Neighbors a)) (μ : Neighbors a → ℝ)
    (d : ℝ) (hp : ∀ i ∈ S, 0 ≤ μ i) (hd : 0 ≤ d)
    (hsum : ∑ i ∈ S, μ i ≤ S.card * d) (k : ℕ) :
    cdf (∏ i ∈ S, (X + C (μ i))) k ≤ cdf (bin S.card d) k := by sorry

theorem dominance (a b : ℕ) (G : Network a b) (d : ℝ)
    (ht : 0 < (trees G).eval 1) (hd : 0 ≤ d) (hsum : budget G ≤ a * d)
    (k : ℕ) : cdf (trees G) (k + 1) ≤ cdf (bin a d) k := by sorry

theorem sharp (a : ℕ) :
    trees (complete a) = X * bin a (a + 1) := by sorry

theorem binomialTail (a k : ℕ) :
    cdf (bin a (a + 1)) k ≤ Real.exp (2 / (a + 2)) * poisson k := by sorry

theorem aldous (a b : ℕ) (G : Network a b) (ht : 0 < (trees G).eval 1)
    (hdeg : ∀ i : Neighbors a, ∑ j, G.w (Sum.inl i) j ≤ a) (k : ℕ) :
    cdf (trees G) (k + 1) ≤ Real.exp (2 / (a + 2)) * poisson k := by sorry

end TreeDegreesChallenge
