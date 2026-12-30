module

public import SparseColours.StatisticDefs
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Failure times with and without repeated pairs. -/

@[expose] public section

open Filter Topology
open scoped Classical
noncomputable section

namespace SparseColours

variable (q : ℕ) [NeZero q] (n r : ℕ)

/-- Survival through m independent draws of loopless pairs. -/
def drawSurvival (m : ℕ) : ℝ :=
  draws (feasible q r) m (0 : Multiset (Pair (Fin n)))

/-- Distribution function of the first failure with replacement. -/
def drawFailure (m : ℕ) : ℝ := 1 - drawSurvival q n r m

/-- Mean of the uncapped failure time via the survival series. -/
def drawMean : ℝ := ∑' m : ℕ, drawSurvival q n r m

/-- Lower quantile with replacement. -/
def drawQuantile (u : ℝ) := sInf {m : ℕ | u ≤ drawFailure q n r m}

/-- Success after k simple draws followed by d independent draws from the full set. -/
def mixedSurvival (k d : ℕ) : ℝ :=
  avg fun ω : Fresh (Fin n) k => draws (feasible q r) d (edgeBag ω)

/-- In one interpolation step, the probability lost on an already used pair is
controlled by the probability of being at the budget. -/
def RepeatStep : Prop :=
  ∀ (Γ n : ℕ), 2 ≤ n → ∀ (q : ℕ) [NeZero q], ∀ r k d : ℕ,
    k < n.choose 2 → k ≤ Γ*n →
    let S := mixedSurvival q n r
    let B := (k:ℝ) * (S k d - S (k+1) d) -
      (n.choose 2:ℝ) * (S k (d+1) - S (k+1) d)
    0 ≤ B ∧ B ≤ Real.exp (8*(Γ:ℝ)^2) * r *
      (drawSurvival q n r (k+d) - drawSurvival q n (r-1) (k+d))

/-- Uniform comparison, including the absolute sum of the distribution function
differences and the displacement of each fixed quantile. -/
structure SamplingLaw : Prop where
  mixed (Γ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ r k d : ℕ, k+d ≤ Γ*n →
        |mixedSurvival q n r k d - (1 - failureProb (Fin n) q r (k+d))| ≤ C / Real.sqrt n
  global (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      let D := fun m => |failureProb (Fin n) q r m - drawFailure q n r m|
      Summable D ∧ (∑' m, D m) ≤ C ∧ ∀ m, D m ≤ C / Real.sqrt n
  quantiles (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      u ≤ drawFailure q n r (drawQuantile q n r u) ∧
      |(drawQuantile q n r u : ℝ) - crossingQuantile (Fin n) q r u| ≤ C

/-- The mean shift from repeated pairs, including its limit for sublinear budgets. -/
structure SamplingMean : Prop where
  estimate (q : ℕ) [NeZero q] (hq : 3 ≤ q) (R : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, r ≤ R*n →
      let δ := drawMean q n r - meanAt q n r - (meanAt q n r / n)^2
      HasSum (drawSurvival q n r) (drawMean q n r) ∧
      -(C/n + C * Real.sqrt ((r:ℝ)/n)) ≤ δ ∧ δ ≤ C/n
  limit (q : ℕ) [NeZero q] (hq : 3 ≤ q) {r : ℕ → ℕ}
      (hr : Tendsto (fun n => (r n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n => drawMean q n (r n) - meanAt q n (r n)) atTop (𝓝 (threshold q 0 ^ 2))

/-- The correction to the failure probability for proper colouring. -/
def RepeatCorrection : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ Γ : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, m+1 ≤ Γ*n →
      let P := failureProb (Fin n) q 0
      0 ≤ P (m+1) - drawFailure q n 0 (m+1) ∧
      |P (m+1) - drawFailure q n 0 (m+1) -
        ((m+1).choose 2:ℝ) / (n.choose 2:ℝ) * (P (m+1) - P m)| ≤ C/n

end SparseColours
