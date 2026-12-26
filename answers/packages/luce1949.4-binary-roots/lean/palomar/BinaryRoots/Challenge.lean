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

open Module BinaryRoots

namespace BinaryRootsChallenge

section

variable {V : Type*} [Fintype V] [DecidableEq V] {X Y B : Matrix V V ℝ} {n : ℕ}

theorem probe_action (hn : n ≠ 0) (hX : Binary X) (hB : X ^ n = B)
    {v : V → ℝ} {r : ℝ} (hv : Probe B n v r) : X *ᵥ v = r • v := by sorry

theorem power_unique (hn : n ≠ 0) (hX : Binary X) (hY : Binary Y)
    (hx : X ^ n = B) (hy : Y ^ n = B)
    (hs : ∀ i x y, Hits B n i x → Hits B n i y → x = y) : X = Y := by sorry

end

section

variable {V : Type*} [Fintype V] {X B : Matrix V V ℝ}

theorem excess_nonnegative (hX : Binary X) (hx : X * X = B) : 0 ≤ excess B := by sorry

theorem tight_square (X B : Matrix V V ℝ) :
    (Binary X ∧ X * X = B ∧ excess B = 0) ↔
    ∃ S N, Binary S ∧ Sᵀ = S ∧ S * S = B ∧ Fringe B N ∧ X = S + N := by sorry

theorem unique_split {S N T M : Matrix V V ℝ}
    (hS : Binary S) (hs : Sᵀ = S) (ha : S * S = B) (hn : Fringe B N)
    (hT : Binary T) (ht : Tᵀ = T) (hb : T * T = B) (hm : Fringe B M)
    (he : S + N = T + M) : S = T ∧ N = M := by sorry

theorem forced_symmetry (hX : Binary X) (hx : X * X = B)
    (hg : excess B = 0) (hf : FewZeros B) : Xᵀ = X := by sorry

theorem uniqueness_reduction (hX : Binary X) (hx : X * X = B) (hg : excess B = 0) :
    (∀ Y, Binary Y → Y * Y = B → Y = X) ↔
    FewZeros B ∧ ∀ Y Z, Binary Y → Binary Z → Yᵀ = Y → Zᵀ = Z →
      Y * Y = B → Z * Z = B → Y = Z := by sorry

end

section

variable {V : Type*} [Fintype V] {X Y B D : Matrix V V ℝ}

theorem root_constraints (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) : Constraints B (X - Y) := by sorry

theorem count_roots (hg : excess B = 0) (hf : FewZeros B)
    {F : Finset (V × V)} (hF : Detects B F) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤ 2 ^ F.card := by sorry

variable [DecidableEq V]

theorem constraints_range (hd : Constraints B D) (v : V → ℝ) :
    Residual B (D *ᵥ v) := by sorry

end

section

variable {V : Type*} [Fintype V] {B : Matrix V V ℝ}

theorem dimension_bound (hg : excess B = 0) (hf : FewZeros B) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤
      2 ^ finrank ℝ (Submodule.span ℝ {D | Constraints B D}) := by sorry

variable [DecidableEq V]

theorem defect_bound (hg : excess B = 0) (hf : FewZeros B) :
    Nat.card {X : Matrix V V ℝ // Binary X ∧ X * X = B} ≤
      2 ^ (finrank ℝ (Submodule.span ℝ {v | Residual B v})).choose 2 := by sorry

end

section

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {X Y B D : Matrix V V ℝ} {U : Matrix V I ℝ}

theorem recover_difference (hd : Constraints B D) (hU : Frame B U) :
    U * (Uᵀ * D * U) * Uᵀ = D := by sorry

theorem diagonal_test (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) (hU : Frame B U)
    (ht : ∀ H : Matrix I I ℝ, Hᵀ = H → (∀ i, (U * H * Uᵀ) i i = 0) → H = 0) :
    X = Y := by sorry

theorem residual_line (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) {u : Matrix V (Fin 1) ℝ} (hu : Frame B u) :
    X = Y := by sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {X Y B : Matrix V V ℝ} {U : Matrix V (Fin 2) ℝ}

theorem plane_test (hX : Binary X) (hY : Binary Y) (hs : Xᵀ = X)
    (ht : Yᵀ = Y) (hx : X * X = B) (hd : Constraints B (X - Y)) (hU : Frame B U) :
    Y * Y = B ↔ Y = X ∨ (Uᵀ * X * U).trace = 0 := by sorry

theorem residual_plane (hX : Binary X) (hY : Binary Y) (hx : X * X = B) (hy : Y * Y = B)
    (hg : excess B = 0) (hf : FewZeros B) (hU : Frame B U)
    (hT : ∀ r : ℝ, Uᵀ * B * U ≠ r • (1 : Matrix _ _ ℝ)) : X = Y := by sorry

end

section

variable {I : Type*} [Fintype I] [DecidableEq I] {a : I → ℝ}

theorem spectral_test {V : Type*} [Fintype V] [DecidableEq V]
    {X Y B : Matrix V V ℝ} (hX : Binary X) (hY : Binary Y)
    (hx : X * X = B) (hy : Y * Y = B) (hg : excess B = 0) (hf : FewZeros B)
    {U : Matrix V I ℝ} (hU : Frame B U)
    (ha : Uᵀ * B * U = diagonal a) (hi : Function.Injective a)
    {t : ℝ} (htr : (Uᵀ * X * U).trace = t)
    (ht : ∀ x y : I → ℝ, (∀ i, x i ^ 2 = a i) → (∀ i, y i ^ 2 = a i) →
      (∑ i, x i) = t → (∑ i, y i) = t → x = y) : X = Y := by sorry

end

end BinaryRootsChallenge
