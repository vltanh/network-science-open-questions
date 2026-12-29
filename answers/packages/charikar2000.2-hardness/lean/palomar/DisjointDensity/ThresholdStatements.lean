module

public import DisjointDensity.ThresholdDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- Integer verification at a rational threshold. See `lem:squared`. -/
theorem squared (V : Type) (G : Arc V) (p q : ℕ) (hq : 0 < q) :
    AtLeast G p q ↔ ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (p:ℝ)/q ≤ density G S T := by sorry

/-- The transformation from Simple Max Cut to a regular simple graph with integral test.
See `thm:maxCut`. -/
theorem maxCut (V : Type) [Fintype V] [Nonempty V] (F : Arc V) (hF : Simple F)
    (k : ℕ) (hk : k ≤ (Fintype.card V)^2) :
    let G := build (padCompl F)
    let M := half (V × Bool)
    let a := Fintype.card V
    Simple G ∧ Regular G ((2*a-1) * width (V × Bool)) ∧
      Fintype.card (Point (V × Bool)) = 2*M ∧ M = 4*a^2*(2*a+1) ∧ 0 < M ∧
      (AtLeast G (M^2 - 2*(a^2-k)) M ↔ ∃ X : Finset V, k ≤ edges F X Xᶜ) := by sorry

end DisjointDensityChallenge
