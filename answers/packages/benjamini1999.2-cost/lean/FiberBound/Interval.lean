module

public import FiberBound.IntervalMix

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- Theorem A `thm:rootInterval`.
All possible mean degrees at a prescribed infinite-cluster probability. -/
theorem rootInterval {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (z : ℝ) :
    z ∈ rootScores R e S θ ↔
      2*θ ≤ z ∧ (z < (1-θ)*b + θ*S.card ∨ θ = 1 ∧ z = S.card) := by
  obtain ⟨hu,heq⟩ := infiniteProfile R e S he b hb θ hθ hθ'
  constructor
  · intro hz
    refine ⟨Interval.lower he hz,?_⟩
    rcases (hu.1 hz).lt_or_eq with h|h
    · exact Or.inl h
    have ht := heq.mp (h ▸ hz)
    exact Or.inr ⟨ht,by simpa [ht] using h⟩
  · rintro ⟨h,h'|⟨ht,rfl⟩⟩
    · obtain ⟨y,hy,hzy,_⟩ := hu.exists_between h'
      exact Interval.between (Interval.lower_mem he hθ hθ') hy h hzy
    · simpa [ht] using heq.mpr ht

end FiberBound
