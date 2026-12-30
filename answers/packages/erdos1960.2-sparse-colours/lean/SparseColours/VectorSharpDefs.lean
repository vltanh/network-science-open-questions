module

public import SparseColours.VectorDefs

/-! Optimal error for nonnegative crossing times under a common binomial translation. -/

@[expose] public section

open Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- The common shift and parity estimates have an error exponent determined
by the smallest palette in the rectangle of crossing times. -/
def SharpJointShift : Prop :=
  ∀ (p Q R : ℕ) [NeZero p], 3 ≤ p → p ≤ Q →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (b M : ℕ) (Z : Fin M → HitIndex p Q R n → ℕ), c*n ≤ b ∧ 0 < M ∧
    (∀ f : (HitIndex p Q R n → ℕ) → ℝ, (∀ x, |f x| ≤ 1) →
      |avg (fun ω => f (hitTimes p Q R n ω)) -
        avg (fun s => fairMean b (fun j => f (fun i => Z s i + j)))| ≤ C/(n:ℝ)^paletteExcess p) ∧
    ∀ (i : HitIndex p Q R n) (g : (HitIndex p Q R n → HitIndex p Q R n → ℤ) → ℝ),
      (∀ d, |g d| ≤ 1) →
      |avg (fun ω =>
        let h := hitTimes p Q R n ω
        (-1 : ℝ) ^ h i * g (hitDiff h))| ≤ C/(n:ℝ)^paletteExcess p

/-- The event that proper p-colourability has already failed at t. -/
def earlyProper {p Q R n : ℕ} (hQ : p ≤ Q) (t : ℕ) (x : HitIndex p Q R n → ℕ) : ℝ :=
  if x (⟨0, Nat.sub_pos_of_lt (Nat.lt_succ_of_le hQ)⟩, ⟨0, Nat.zero_lt_succ _⟩) ≤ t then 1 else 0

/-- One test separates the law from every translation by a binomial with at
least a*n trials. The pointwise estimate persists under all independent mixtures. -/
def ShiftObstruction : Prop :=
  ∀ (p Q R : ℕ) [NeZero p], 3 ≤ p → ∀ (hQ : p ≤ Q) (a : ℝ), 0 < a →
    ∃ (D : ℕ) (c : ℝ), 0 < D ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ b : ℕ, a*n ≤ b → ∀ z : HitIndex p Q R n → ℕ,
        c/(n:ℝ)^paletteExcess p ≤ avg (fun ω => earlyProper hQ (n/D) (hitTimes p Q R n ω)) -
          fairMean b (fun j => earlyProper hQ (n/D) (fun i => z i + j))

end SparseColours
