module

public import FiberBound.CubicDefs

public section

open Finset FiberBound FiberBound.Cubic
open scoped Classical

namespace FiberBoundChallenge

theorem portPrice (M : Finset Seat) (h : (fullPorts M).Nonempty) :
    22 * cycleCount M + 2 * #(fullPorts M) + 40 ≤ 27 * M.card := by sorry

theorem decagonModel :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 := by sorry

theorem decagonFinite : IsLUB (finiteScores joined) (27/11) := by sorry

theorem decagonInvariant {G : Type} [Group G] (e : G ≃ Corner) (S : Finset G)
    (he : decagonChart e S) :
    IsLUB (periodicDecagon e) (12/5) ∧ IsLUB (lawScores joined e) (12/5) ∧
    IsLUB (bondScores joined e S) (12/5) := by sorry

theorem degreeThree :
    Countable Corner ∧ Infinite Corner ∧
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 ∧ IsGLB (boundaryRatios e S) (6/11) ∧
      IsLUB (finiteScores joined) (27/11) ∧ IsLUB (bondScores joined e S) (12/5) ∧
      12/5 ∉ bondScores joined e S ∧ 12/5 < (S.card:ℝ) - 6/11 := by sorry

theorem lowDegree {V G : Type} [Countable V] [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hd : S.card ≤ 2) :
    IsLUB (finiteScores R) S.card ∧ IsLUB (bondScores R e S) S.card := by sorry

end FiberBoundChallenge
