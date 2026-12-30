module

public import FiberBound.Segments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- Theorem F, partition formulation `thm:closedRegion`.
The equivalent limit region using finite-cell laws. -/
theorem closedRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by
  exact ⟨fun ⟨hx,hx',hy,hy'⟩ => Clique.inside x y hx hx' hy hy',Clique.necessary x y⟩

end FiberBound
