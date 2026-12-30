module

public import FiberBound.RenewalUpper
public import FiberBound.RenewalMix

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

/-- Equation (3) `thm:infiniteProfile`.
The supremum of expected root degree at fixed infinite-cluster probability,
with the criterion for attainment. -/
theorem infiniteProfile {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    IsLUB (rootScores R e S θ) ((1-θ)*b + θ*S.card) ∧
    ((1-θ)*b + θ*S.card ∈ rootScores R e S θ ↔ θ = 1) := by
  refine ⟨⟨fun z hz => ?_,fun u hu => ?_⟩,⟨fun hz => ?_,fun hp => ?_⟩⟩
  · rcases hθ'.eq_or_lt with rfl|ht
    · simpa using Renewal.bounded hz
    · exact (Renewal.strict he hb hθ ht hz).le
  · rw [← le_sub_iff_add_le]
    exact Renewal.weighted_lub hb (sub_nonneg.mpr hθ') fun z hz =>
      le_sub_iff_add_le.mpr (hu (Renewal.mixture he hθ hθ' hz))
  · exact hθ'.eq_of_not_lt fun ht => (Renewal.strict he hb hθ ht hz).false
  · obtain ⟨z,hz⟩ := hb.nonempty
    simpa [hp] using Renewal.mixture he hθ hθ' hz

end FiberBound
