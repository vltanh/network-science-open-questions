module

public import SparseColours.VectorDefs

/-! Optimal error for nonnegative crossing times under a common binomial translation. -/

@[expose] public section

open Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- The joint approximation and the parity estimate with quadratic decay of the error. -/
def SharpJointShift : Prop :=
  ∀ Q R : ℕ, 3 ≤ Q → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (b M : ℕ) (Z : Fin M → HitIndex Q R n → ℕ), c*n ≤ b ∧ 0 < M ∧
    (∀ f : (HitIndex Q R n → ℕ) → ℝ, (∀ x, |f x| ≤ 1) →
      |avg (fun ω => f (hitTimes Q R n ω)) -
        avg (fun s => fairMean b (fun j => f (fun i => Z s i + j)))| ≤ C/(n:ℝ)^2) ∧
    ∀ (i : HitIndex Q R n) (g : (HitIndex Q R n → HitIndex Q R n → ℤ) → ℝ),
      (∀ d, |g d| ≤ 1) →
      |avg (fun ω =>
        let h := hitTimes Q R n ω
        (-1 : ℝ) ^ h i * g (hitDiff h))| ≤ C/(n:ℝ)^2

/-- The event that proper three-colourability has already failed at t. -/
def earlyThree {Q R n : ℕ} (hQ : 3 ≤ Q) (t : ℕ) (x : HitIndex Q R n → ℕ) : ℝ :=
  if x (⟨0, by omega⟩, ⟨0, by omega⟩) ≤ t then 1 else 0

/-- One test separates the law from every translation by a binomial with at
least a*n trials. The pointwise estimate persists under all independent mixtures. -/
def ShiftObstruction : Prop :=
  ∀ (Q R : ℕ) (hQ : 3 ≤ Q) (a : ℝ), 0 < a →
    ∃ (D : ℕ) (c : ℝ), 0 < D ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℕ, a*n ≤ b → ∀ z : HitIndex Q R n → ℕ,
        c/(n:ℝ)^2 ≤ avg (fun ω => earlyThree hQ (n/D) (hitTimes Q R n ω)) -
          fairMean b (fun j => earlyThree hQ (n/D) (fun i => z i + j))

end SparseColours
