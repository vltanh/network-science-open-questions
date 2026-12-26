module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Log

@[expose] public section

open Matrix

namespace CliqueScores

variable {V : Type*}

/-- The matrix of mutual choices on a labeled set. -/
def Mutual (S : Matrix V V ℝ) : Prop :=
  Sᵀ = S ∧ (∀ i, S i i = 0) ∧ ∀ i j, S i j = 0 ∨ S i j = 1

def Complete (S : Matrix V V ℝ) (C : Finset V) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → S i j = 1

/-- Maximal under inclusion, with the size convention of Luce and Perry. -/
def Clique (S : Matrix V V ℝ) (C : Finset V) : Prop :=
  3 ≤ C.card ∧ Complete S C ∧ ∀ D, C ⊆ D → Complete S D → D = C

/-- The sum over the principal block on C. -/
noncomputable def score (A : Matrix V V ℝ) (C : Finset V) : ℝ :=
  ∑ i ∈ C, ∑ j ∈ C, A i j

noncomputable def capacity (C : Finset V) : ℝ := C.card * ((C.card : ℝ) - 1)

/-- The cutoff lies midway between the complete and one-edge-short counts. -/
def Pass (A : Matrix V V ℝ) (C : Finset V) : Prop :=
  capacity C - 1 < score A C

/-- The scalar update for the inverse power Newton polynomial. -/
noncomputable def step (p : ℕ) (t : ℝ) : ℝ := t * (1 + (p : ℝ)⁻¹ * (1 - t ^ p))

noncomputable def rate (p : ℕ) : ℝ := p / ((p : ℝ) + 1)

/-- The spectral factor of the output, where the supplied exponent is d + 1. -/
noncomputable def factor (d : ℕ) (R s : ℝ) : ℕ → ℝ
  | 0 => s ^ d * (R ^ d)⁻¹
  | k + 1 => step (d + 1) (factor d R s k)

/-- Rounds for q labels and a power of order d + 1. -/
def rounds (q d : ℕ) : ℕ := (d + 1) * ((Nat.log 2 (2 * q * q) + 1) * d)

noncomputable def rounded (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (round (A i j) : ℝ)

variable [DecidableEq V]

def Selects (A : Matrix V V ℝ) (C : Finset V) : Prop :=
  3 ≤ C.card ∧ Pass A C ∧ ∀ i ∉ C, ¬ Pass A (insert i C)

variable [Fintype V]

/-- The update uses a scaled power of the observed matrix and its correction. -/
noncomputable def gain (p : ℕ) (Z : Matrix V V ℝ) : Matrix V V ℝ :=
  1 + (p : ℝ)⁻¹ • (1 - Z)

/-- Applying the identity map gives the exact rational polynomial.
    An entrywise rounding map specifies a finite-precision evaluation. -/
noncomputable def run (f : Matrix V V ℝ → Matrix V V ℝ)
    (B : Matrix V V ℝ) (d : ℕ) (R : ℝ) : ℕ → Matrix V V ℝ × Matrix V V ℝ
  | 0 =>
    let b := (R ^ d)⁻¹
    (f (b • B), f ((b ^ (d + 1)) • B ^ d))
  | k + 1 =>
    let M := run f B d R k
    let H := gain (d + 1) M.2
    (f (M.1 * H), f (M.2 * H ^ (d + 1)))

noncomputable def estimate (B : Matrix V V ℝ) (d : ℕ) (R : ℝ) (k : ℕ) : Matrix V V ℝ :=
  (run id B d R k).1

/-- A rational matrix polynomial independent of the unknown relation. -/
noncomputable def filterMatrix (B : Matrix V V ℝ) (d : ℕ) : Matrix V V ℝ :=
  estimate B d (Fintype.card V) (rounds (Fintype.card V) d)

/-- Rounding to multiples of the reciprocal of D. -/
noncomputable def grid (D : ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (round (D * A i j) : ℝ) / D

/-- A dyadic denominator for each rounded state, with no intermediate truncations. -/
def denominator (q d : ℕ) : ℕ :=
  2 ^ (6 * rounds q d + Nat.log 2 (4 * q ^ 3) + 1)

noncomputable def finiteMatrix (B : Matrix V V ℝ) (d : ℕ) : Matrix V V ℝ :=
  let q := Fintype.card V
  (run (grid (denominator q d)) B d q (rounds q d)).1

end CliqueScores
