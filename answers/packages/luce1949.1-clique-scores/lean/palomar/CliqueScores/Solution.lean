module

public import CliqueScores.Local

public section

open Matrix CliqueScores
open scoped Matrix.Norms.L2Operator

namespace CliqueScoresChallenge

section

variable {p d : ℕ} {s R t : ℝ}

theorem step_interval (hp : p ≠ 0) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ step p t ∧ step p t ≤ 1 := by
  exact CliqueScores.step_interval hp ht ht'

theorem factor_contraction (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    factor d R s 0 * (1 - factor d R s k) ≤
      rate (d + 1) ^ k * factor d R s k := by
  exact CliqueScores.factor_contraction he hR hs k

theorem scalar_error (hd : d ≠ 0) (he : Even d) (hR : 0 < R) (hs : |s| ≤ R) (k : ℕ) :
    |s * factor d R s k - s| ^ d ≤ R ^ d * rate (d + 1) ^ k := by
  exact CliqueScores.scalar_error hd he hR hs k

theorem budget {q : ℕ} (hq : q ≠ 0) (d : ℕ) :
    (q : ℝ) ^ d * rate (d + 1) ^ rounds q d ≤ ((2 * (q : ℝ))⁻¹) ^ d := by
  exact CliqueScores.budget hq d

end

section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {S A U : Matrix V V ℝ} {v : V → ℝ} {s R : ℝ}

theorem state_eigen (h : S *ᵥ v = s • v) (d : ℕ) (R : ℝ) (k : ℕ) :
    (run id (S ^ (d + 1)) d R k).1 *ᵥ v = (s * factor d R s k) • v ∧
    (run id (S ^ (d + 1)) d R k).2 *ᵥ v = (factor d R s k ^ (d + 1)) • v := by
  exact CliqueScores.state_eigen h d R k

theorem quadratic_error {d : ℕ} (hd : d ≠ 0) (he : Even d) (hs : Sᵀ = S)
    (hR : 0 < R) (hr : ∀ i, ∑ j, |S i j| ≤ R) {k : ℕ} {ε : ℝ}
    (hp : 0 ≤ ε) (hk : R ^ d * rate (d + 1) ^ k ≤ ε ^ d) (z : V → ℝ) :
    |z ⬝ᵥ estimate (S ^ (d + 1)) d R k *ᵥ z - z ⬝ᵥ S *ᵥ z| ≤ (z ⬝ᵥ z) * ε := by
  exact CliqueScores.quadratic_error hd he hs hR hr hp hk z

end

section

variable {V : Type*} [DecidableEq V] {S A : Matrix V V ℝ} {C : Finset V}

theorem score_gap (hS : Mutual S) (C : Finset V) :
    (Complete S C → score S C = capacity C) ∧
    (¬ Complete S C → score S C ≤ capacity C - 2) := by
  exact CliqueScores.score_gap hS C

theorem selector (hS : Mutual S) (ha : ∀ D, |score A D - score S D| < 1)
    (C : Finset V) : Selects A C ↔ Clique S C := by
  exact CliqueScores.selector hS ha C

variable [Fintype V]

theorem score_accuracy (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    |score (filterMatrix (S ^ (d + 1)) d) C - score S C| ≤ 1 / 2 := by
  exact CliqueScores.score_accuracy hS he C

theorem from_power (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    Selects (filterMatrix (S ^ (d + 1)) d) C ↔ Clique S C := by
  exact CliqueScores.from_power hS he C

theorem from_cube (hS : Mutual S) (C : Finset V) :
    Selects (filterMatrix (S ^ 3) 2) C ↔ Clique S C := by
  exact CliqueScores.from_cube hS C

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {S W : Matrix V V ℝ}

theorem round_power (hS : Mutual S) {p : ℕ}
    (h : ∀ i j, |W i j - (S ^ p) i j| < 1 / 2) : rounded W = S ^ p := by
  exact CliqueScores.round_power hS h

theorem from_measurements (hS : Mutual S) {d : ℕ} (he : Even d)
    (h : ∀ i j, |W i j - (S ^ (d + 1)) i j| < 1 / 2) (C : Finset V) :
    Selects (filterMatrix (rounded W) d) C ↔ Clique S C := by
  exact CliqueScores.from_measurements hS he h C

end

section

theorem sharp_half {d : ℕ} (he : Even d) :
    ∃ (S T W : Matrix (Fin 5) (Fin 5) ℝ) (C : Finset (Fin 5)),
      Mutual S ∧ Mutual T ∧ Clique S C ∧ ¬ Clique T C ∧
      (∀ i j, |W i j - (S ^ (d + 1)) i j| ≤ 1 / 2) ∧
      (∀ i j, |W i j - (T ^ (d + 1)) i j| ≤ 1 / 2) := by
  exact CliqueScores.sharp_half he

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] {S U A : Matrix V V ℝ}
    {R η : ℝ}

theorem state_bounds (hs : Sᵀ = S) (hR : 0 < R)
    (hr : ∀ i, ∑ j, |S i j| ≤ R) {d : ℕ} (he : Even d) (k : ℕ) :
    ‖(run id (S ^ (d + 1)) d R k).1‖ ≤ R ∧
    ‖(run id (S ^ (d + 1)) d R k).2‖ ≤ 1 := by
  exact CliqueScores.state_bounds hs hR hr he k

theorem grid_bound (A : Matrix V V ℝ) {D : ℝ} (hD : 0 < D) :
    ‖grid D A - A‖ ≤ Fintype.card V * D⁻¹ := by
  exact CliqueScores.grid_bound A hD

end

section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} {e R : ℝ} {Y Z Y' Z' : Matrix V V ℝ}

theorem update_bound (hp : p ≠ 0) (hR : 0 ≤ R) (he : 0 ≤ e) (he' : e ≤ 1)
    (hY : ‖Y‖ ≤ R) (hZ : ‖Z‖ ≤ 1) (h₁ : ‖Y' - Y‖ ≤ R * e) (h₂ : ‖Z' - Z‖ ≤ e) :
    ‖Y' * gain p Z' - Y * gain p Z‖ ≤ R * (54 * e) ∧
    ‖Z' * gain p Z' ^ p - Z * gain p Z ^ p‖ ≤ 54 * e := by
  exact CliqueScores.update_bound hp hR he he' hY hZ h₁ h₂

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
      64 ^ k * η := by
  exact CliqueScores.propagated hs hR hr he hf hη k hk

theorem finite_accuracy (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    |score (finiteMatrix (S ^ (d + 1)) d) C - score S C| ≤ 3 / 4 := by
  exact CliqueScores.finite_accuracy hS he C

theorem finite_from_power (hS : Mutual S) {d : ℕ} (he : Even d) (C : Finset V) :
    Selects (finiteMatrix (S ^ (d + 1)) d) C ↔ Clique S C := by
  exact CliqueScores.finite_from_power hS he C

theorem finite_from_measurements (hS : Mutual S) {d : ℕ} (he : Even d)
    (h : ∀ i j, |W i j - (S ^ (d + 1)) i j| < 1 / 2) (C : Finset V) :
    Selects (finiteMatrix (rounded W) d) C ↔ Clique S C := by
  exact CliqueScores.finite_from_measurements hS he h C

end

section

theorem local_obstruction :
    ∃ (S T : Matrix (Fin 7) (Fin 7) ℝ) (C : Finset (Fin 7)),
      Mutual S ∧ Mutual T ∧ Clique S C ∧ ¬ Complete T C ∧
      (∀ i, (S ^ 2) i i = (T ^ 2) i i ∧ (S ^ 3) i i = (T ^ 3) i i) ∧
      (∀ i ∈ C, ∀ j ∈ C, (S ^ 2) i j = (T ^ 2) i j ∧ (S ^ 3) i j = (T ^ 3) i j) := by
  exact CliqueScores.local_obstruction

end

end CliqueScoresChallenge
