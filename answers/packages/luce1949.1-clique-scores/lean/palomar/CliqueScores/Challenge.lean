module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.CStarAlgebra.Matrix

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

open CliqueScores
open scoped Matrix.Norms.L2Operator

namespace CliqueScoresChallenge

section

variable {p d : ℕ} {s R t : ℝ}

theorem step_interval (hp : p ≠ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ step p t ∧ step p t ≤ 1 := by sorry

theorem factor_contraction (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    factor d R s 0 * (1 - factor d R s k) ≤
      rate (d + 1) ^ k * factor d R s k := by sorry

theorem scalar_error (hd : d ≠ 0) (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    |s * factor d R s k - s| ^ d ≤ R ^ d * rate (d + 1) ^ k := by sorry

theorem budget {q : ℕ} (hq : q ≠ 0) (d : ℕ) :
    (q : ℝ) ^ d * rate (d + 1) ^ rounds q d ≤ ((2 * (q : ℝ))⁻¹) ^ d := by sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S A U : Matrix V V ℝ} {v : V → ℝ} {s R : ℝ}

theorem state_eigen (h : S *ᵥ v = s • v) (d : ℕ) (R : ℝ) (k : ℕ) :
    (run id (S ^ (d + 1)) d R k).1 *ᵥ v = (s * factor d R s k) • v ∧
    (run id (S ^ (d + 1)) d R k).2 *ᵥ v = (factor d R s k ^ (d + 1)) • v := by sorry

theorem quadratic_error {d : ℕ} (hd : d ≠ 0) (he : Even d) (hs : Sᵀ = S)
    (hR : 0 < R) (hr : ∀ i, ∑ j, |S i j| ≤ R) {k : ℕ} {ε : ℝ}
    (hp : 0 ≤ ε) (hk : R ^ d * rate (d + 1) ^ k ≤ ε ^ d) (z : V → ℝ) :
    |z ⬝ᵥ estimate (S ^ (d + 1)) d R k *ᵥ z - z ⬝ᵥ S *ᵥ z| ≤ (z ⬝ᵥ z) * ε := by sorry

end

section

variable {V : Type*} [DecidableEq V] {S A : Matrix V V ℝ} {C : Finset V}

theorem score_gap (hS : Mutual S) (C : Finset V) :
    (Complete S C → score S C = capacity C) ∧
    (¬ Complete S C → score S C ≤ capacity C - 2) := by sorry

theorem selector (hS : Mutual S) (ha : ∀ D, |score A D - score S D| < 1)
    (C : Finset V) : Selects A C ↔ Clique S C := by sorry

variable [Fintype V]

theorem score_accuracy (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    |score (filterMatrix (S ^ (d + 1)) d) C - score S C| ≤ 1 / 2 := by sorry

theorem from_power (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    Selects (filterMatrix (S ^ (d + 1)) d) C ↔ Clique S C := by sorry

theorem from_cube (hS : Mutual S) (C : Finset V) :
    Selects (filterMatrix (S ^ 3) 2) C ↔ Clique S C := by sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {S W : Matrix V V ℝ}

theorem round_power (hS : Mutual S) {p : ℕ}
    (h : ∀ i j, |W i j - (S ^ p) i j| < 1 / 2) : rounded W = S ^ p := by sorry

theorem from_measurements (hS : Mutual S) {d : ℕ} (he : Even d)
    (h : ∀ i j, |W i j - (S ^ (d + 1)) i j| < 1 / 2) (C : Finset V) :
    Selects (filterMatrix (rounded W) d) C ↔ Clique S C := by sorry

end

section

theorem sharp_half {d : ℕ} (he : Even d) :
    ∃ (S T W : Matrix (Fin 5) (Fin 5) ℝ) (C : Finset (Fin 5)),
      Mutual S ∧ Mutual T ∧ Clique S C ∧ ¬ Clique T C ∧
      (∀ i j, |W i j - (S ^ (d + 1)) i j| ≤ 1 / 2) ∧
      (∀ i j, |W i j - (T ^ (d + 1)) i j| ≤ 1 / 2) := by sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {S U A : Matrix V V ℝ}
    {R η : ℝ}

theorem state_bounds (hs : Sᵀ = S) (hR : 0 < R)
    (hr : ∀ i, ∑ j, |S i j| ≤ R) {d : ℕ} (he : Even d) (k : ℕ) :
    ‖(run id (S ^ (d + 1)) d R k).1‖ ≤ R ∧
    ‖(run id (S ^ (d + 1)) d R k).2‖ ≤ 1 := by sorry

theorem grid_bound (A : Matrix V V ℝ) {D : ℝ} (hD : 0 < D) :
    ‖grid D A - A‖ ≤ Fintype.card V * D⁻¹ := by sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} {e R : ℝ} {Y Z Y' Z' : Matrix V V ℝ}

theorem update_bound (hp : p ≠ 0) (hR : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1)
    (hY : ‖Y‖ ≤ R) (hZ : ‖Z‖ ≤ 1) (h₁ : ‖Y' - Y‖ ≤ R * e) (h₂ : ‖Z' - Z‖ ≤ e) :
    ‖Y' * gain p Z' - Y * gain p Z‖ ≤ R * (54 * e) ∧
    ‖Z' * gain p Z' ^ p - Z * gain p Z ^ p‖ ≤ 54 * e := by sorry

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {S W : Matrix V V ℝ}
    {R η : ℝ} {f : Matrix V V ℝ → Matrix V V ℝ}

theorem propagated [Nonempty V] (hs : Sᵀ = S) (hR : 1 ≤ R)
    (hr : ∀ i, ∑ j, |S i j| ≤ R) {d : ℕ} (he : Even d)
    (hf : ∀ X, ‖f X - X‖ ≤ η) (hη : 0 ≤ η) (k : ℕ) (hk : 64 ^ k * η ≤ 1) :
    ‖(run f (S ^ (d + 1)) d R k).1 - (run id (S ^ (d + 1)) d R k).1‖ ≤
      R * (64 ^ k * η) ∧
    ‖(run f (S ^ (d + 1)) d R k).2 - (run id (S ^ (d + 1)) d R k).2‖ ≤
      64 ^ k * η := by sorry

theorem finite_accuracy (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    |score (finiteMatrix (S ^ (d + 1)) d) C - score S C| ≤ 3 / 4 := by sorry

theorem finite_from_power (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    Selects (finiteMatrix (S ^ (d + 1)) d) C ↔ Clique S C := by sorry

theorem finite_from_measurements (hS : Mutual S) {d : ℕ} (he : Even d)
    (h : ∀ i j, |W i j - (S ^ (d + 1)) i j| < 1 / 2) (C : Finset V) :
    Selects (finiteMatrix (rounded W) d) C ↔ Clique S C := by sorry

end

section

theorem local_obstruction :
    ∃ (S T : Matrix (Fin 7) (Fin 7) ℝ) (C : Finset (Fin 7)),
      Mutual S ∧ Mutual T ∧ Clique S C ∧ ¬ Complete T C ∧
      (∀ i, (S ^ 2) i i = (T ^ 2) i i ∧ (S ^ 3) i i = (T ^ 3) i i) ∧
      (∀ i ∈ C, ∀ j ∈ C, (S ^ 2) i j = (T ^ 2) i j ∧ (S ^ 3) i j = (T ^ 3) i j) := by sorry

end

end CliqueScoresChallenge
