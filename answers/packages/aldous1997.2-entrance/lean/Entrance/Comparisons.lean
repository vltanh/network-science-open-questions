module

public import Entrance.Residual
public import Entrance.JumpMass
public import Entrance.Port

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Passage

private theorem finite_prefix {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B J : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ}
    {s t p₁ τ κ : ℝ} {c : ℕ → ℝ} (h : ProcessFacts μ B J T s t p₁ τ κ c) :
    PrefixFacts s τ κ c (fun u => μ.real {ω | s ≤ peak (height B J τ κ) u ω}) := by
  filter_upwards [positiveTime] with u hu
  intro θ hθ δ hδ v hv
  obtain ⟨hm, hm'⟩ := h.measurable u hu
  have hweak := weakCrossing _ _ (s-δ) (fun m => map_prob (hm' m))
    (map_prob hm) (h.prefixes u hu)
  have hv' : v < (μ.map (peak (height B J τ κ) u)).real (Set.Ioi (s-δ)) := by
    rw [real_map hm measurableSet_Ioi]
    refine hv.trans_le (measureReal_mono ?_)
    intro ω hω
    exact lt_of_lt_of_le (sub_lt_self s hδ) hω
  filter_upwards [hweak.1 v hv'] with m hmv
  rw [real_map (hm' m) measurableSet_Ioi] at hmv
  exact hmv.trans (h.maximal u hu m θ hθ δ hδ)

end Passage

/-- Open and closed crossing estimates for a single limiting process.
See `lem:process-comparisons`. -/
theorem processComparisons (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B J : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (s t p₁ τ κ : ℝ)
    (c : ℕ → ℝ) (hs : 0 < s) (hc : ∀ i, 0 ≤ c i)
    (h : ProcessFacts μ B J T s t p₁ τ κ c) :
    PathFacts s t p₁ τ κ c (fun u => μ.real {ω | s < peak (height B J τ κ) u ω})
      (fun u => μ.real {ω | s ≤ peak (height B J τ κ) u ω}) := by
  refine ⟨Passage.finite_prefix h, Passage.terminal h, ?_, ?_, ?_⟩
  · rintro rfl
    exact Passage.residual_test h
  · rintro rfl C hC
    exact Passage.shifted hc h hC
  · rintro rfl C hC ht
    exact Passage.support hs hc h hC ht

end Entrance
