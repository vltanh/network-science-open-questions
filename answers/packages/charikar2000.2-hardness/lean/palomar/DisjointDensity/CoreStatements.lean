module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- Putting the entire clique in both sets realizes the fixed-size score. See `lem:coreLift`. -/
theorem coreLift (V : Type) (F : Arc V) (C X : Finset V) (h : Disjoint X C) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    #(C ∪ X) = #C + #X ∧
      edges G (C ∪ X) (C ∪ X) = #C * (#C - 1) + edges F X X := by sorry

/-- A lower bound on overlap reduces to an induced subgraph of prescribed size.
See `thm:coreBound`. -/
theorem coreBound (V : Type) (F : Arc V) (C W : Finset V) (k : ℕ)
    (hw : ∀ i j, F i j → i ∈ W ∧ j ∈ W)
    (hc : 6 * #W + 1 ≤ #C) (hk : k ≤ #C) (S T : Finset V)
    (hst : #C + k ≤ #(S ∩ T)) :
    let G : Arc V := fun i j =>
      (i ∈ C ∧ j ∈ C ∧ i ≠ j) ∨ (i ∉ C ∧ j ∉ C ∧ F i j)
    ∃ X : Finset V, Disjoint X C ∧ #X = k ∧
      (edges G S T : ℝ) * (#C + k) ≤
        ((#C : ℝ) * (#C - 1 : ℕ) + edges F X X) * scale S T := by sorry

end DisjointDensityChallenge
