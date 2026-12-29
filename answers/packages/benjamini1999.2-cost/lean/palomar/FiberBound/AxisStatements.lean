module

public import FiberBound.AxisDefs

public section

open Finset FiberBound FiberBound.Axis
open scoped Classical

namespace FiberBoundChallenge

theorem axisGraph (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    Virtual.treeChart (adjacent A) frame (jumps A) ∧
    (jumps A).card = 2*A.card^2 := by sorry

theorem gateEstimate (A : Finset ℕ) (h₀ : 0 ∈ A) (K : Finset Point) :
    ∃ Q : Finset Words, fits A K Q ∧
      2*(A.card:ℝ)*(K.card - (A.card:ℝ)*Q.card) ≤
        (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)*K.card - ∑ v ∈ K, induced (adjacent A) K v) := by sorry

theorem axisFinite (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
    IsGLB (boundaryRatios frame (jumps A)) (2*(A.card:ℝ)^2-2*A.card) := by sorry

theorem packingUpper (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    ∀ b ∈ bondScores (adjacent A) frame (jumps A),
      2*(A.card:ℝ)*(1-ρ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by sorry

theorem packingLower (A : Finset ℕ) (h₀ : 0 ∈ A)
    (T : Set ℤ) (hp : packing A T) (P : ℕ) (hP : 0 < P) (ht : repeats T P)
    (n : ℕ) (hn : 0 < n) :
    ∃ b ∈ Virtual.periodic (adjacent A) frame,
      (2+(2*(A.card:ℝ)-2)*covered A T P)*(1-1/(n:ℝ)) ≤ b := by sorry

theorem tilePeriod (A : Finset ℕ) :
    tiles A ↔ ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ (∀ x, hit A T x) ∧
      0 < P ∧ P ≤ 2^(A.sup id) ∧ repeats T P := by sorry

theorem tilingCriterion (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      IsLUB (Virtual.periodic (adjacent A) frame) (b:ℝ) ∧
      IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
      (b:ℝ) ≤ 2*A.card ∧ ((b:ℝ) = 2*A.card ↔ tiles A) := by sorry

theorem packingBounds (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (b : ℝ) (hb : IsLUB (bondScores (adjacent A) frame (jumps A)) b) :
    ∃ δ ∈ Set.Icc (0:ℝ) 1,
      IsLUB {ρ : ℝ | ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ 0 < P ∧
        repeats T P ∧ ρ = covered A T P} δ ∧
      2+(2*(A.card:ℝ)-2)*δ ≤ b ∧
      2*(A.card:ℝ)*(1-δ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) ∧
      (δ = 1 ↔ tiles A) := by sorry

theorem rankTwo :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      5 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 57/10 ∧ (b:ℝ) < 6 := by sorry

theorem chargeUpper :
    let A : Finset ℕ := {0,1,3}
    ∀ b ∈ bondScores (adjacent A) frame (jumps A), b ≤ 104/19 := by sorry

theorem trackLower (n : ℕ) (hn : 0 < n) :
    let A : Finset ℕ := {0,1,3}
    ∃ b ∈ Virtual.periodic (adjacent A) frame, 104/19*(1-1/(n:ℝ)) ≤ b := by sorry

theorem rankTwoExact :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    IsLUB (Virtual.periodic (adjacent A) frame) (104/19) ∧
    IsLUB (bondScores (adjacent A) frame (jumps A)) (104/19) ∧
    104/19 ∉ bondScores (adjacent A) frame (jumps A) := by sorry

end FiberBoundChallenge
