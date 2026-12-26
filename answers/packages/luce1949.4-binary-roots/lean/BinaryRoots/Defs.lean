module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open Matrix

namespace BinaryRoots

variable {V : Type*}

/-- Adjacency matrices of loopless relations. Symmetry is a separate condition. -/
def Binary (X : Matrix V V ℝ) : Prop :=
  (∀ i j, X i j = 0 ∨ X i j = 1) ∧ ∀ i, X i i = 0

variable [Fintype V]

/-- A nonzero eigenvector spanning its real eigenspace, with a choice of real root. -/
def Probe (B : Matrix V V ℝ) (n : ℕ) (v : V → ℝ) (r : ℝ) : Prop :=
  v ≠ 0 ∧ B *ᵥ v = (r ^ n) • v ∧
  (∀ w, B *ᵥ w = (r ^ n) • w → ∃ c : ℝ, w = c • v) ∧
  (Odd n ∨ (0 ≤ r ∧ ∀ i, 0 ≤ v i))

/-- The binary row indexed by i matches the target sums of all probes. -/
def Hits (B : Matrix V V ℝ) (n : ℕ) (i : V) (x : V → ℝ) : Prop :=
  x i = 0 ∧ (∀ j, x j = 0 ∨ x j = 1) ∧
  ∀ v r, Probe B n v r → x ⬝ᵥ v = r * v i

/-- The total number of two-step walks in excess of the reciprocal contribution. -/
noncomputable def excess (B : Matrix V V ℝ) : ℝ :=
  (∑ i, ∑ j, B i j) - ∑ i, (B i i) ^ 2

/-- Matrices with at most one zero on the diagonal. -/
def FewZeros (B : Matrix V V ℝ) : Prop :=
  ∀ i j, B i i = 0 → B j j = 0 → i = j

/-- The one-way edges in a tight square can only occur on zero diagonal labels. -/
def Fringe (B N : Matrix V V ℝ) : Prop :=
  Binary N ∧ N * N = 0 ∧ ∀ i j, N i j ≠ 0 → B i i = 0 ∧ B j j = 0

/-- The homogeneous constraints for differences of symmetric roots. -/
def Constraints (B D : Matrix V V ℝ) : Prop :=
  Dᵀ = D ∧ (∀ i, D i i = 0) ∧ Commute D B ∧ D *ᵥ 1 = 0 ∧
  D *ᵥ B.diag = 0 ∧ ∀ v, B *ᵥ v = 0 → D *ᵥ v = 0

/-- Coordinates that determine every solution of the homogeneous linear equations. -/
def Detects (B : Matrix V V ℝ) (F : Finset (V × V)) : Prop :=
  ∀ D, Constraints B D → (∀ p ∈ F, D p.1 p.2 = 0) → D = 0

variable [DecidableEq V]

/-- Orthogonality to all known walk columns and the kernel of the square. -/
def Residual (B : Matrix V V ℝ) (v : V → ℝ) : Prop :=
  (∀ k : ℕ, (B ^ k *ᵥ 1) ⬝ᵥ v = 0) ∧
  (∀ k : ℕ, (B ^ k *ᵥ B.diag) ⬝ᵥ v = 0) ∧
  ∀ w, B *ᵥ w = 0 → w ⬝ᵥ v = 0

/-- The columns of U form an orthonormal basis of the residual subspace. -/
def Frame {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix V V ℝ) (U : Matrix V I ℝ) : Prop :=
  Uᵀ * U = 1 ∧ (∀ i, Residual B (U.col i)) ∧
  ∀ v, Residual B v → U *ᵥ Uᵀ *ᵥ v = v

end BinaryRoots
