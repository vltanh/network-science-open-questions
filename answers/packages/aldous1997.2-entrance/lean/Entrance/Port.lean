module

public import Entrance.Maximal
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

theorem map_prob {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

theorem real_map {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {S : Set ℝ} (hS : MeasurableSet S) :
    (μ.map f).real S = μ.real {ω | f ω ∈ S} := by
  rw [measureReal_def, Measure.map_apply hf hS]
  rfl

/-- Portmanteau for strict and weak scalar crossings at a fixed level.
See `lem:weak-crossing`. -/
theorem weakCrossing (M : ℕ → Measure ℝ) (L : Measure ℝ) (s : ℝ)
    (hM : ∀ n, IsProbabilityMeasure (M n)) (hL : IsProbabilityMeasure L) (hw : WeakReal M L) :
    (∀ v < L.real (Set.Ioi s), ∀ᶠ n in atTop, v ≤ (M n).real (Set.Ioi s)) ∧
    (∀ v > L.real (Set.Ici s), ∀ᶠ n in atTop, (M n).real (Set.Ici s) ≤ v) := by
  let R : ℕ → ProbabilityMeasure ℝ := fun n => ⟨M n, hM n⟩
  let P : ProbabilityMeasure ℝ := ⟨L, hL⟩
  have ht : Tendsto R atTop (𝓝 P) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr ?_
    intro f
    exact hw f f.continuous ⟨‖f‖, fun x => by simpa using f.norm_coe_le_norm x⟩
  have hmn : ∀ n S, M n S ≠ ⊤ := by
    intro n S
    let : IsProbabilityMeasure (M n) := hM n
    exact measure_ne_top _ _
  have hln : ∀ S, L S ≠ ⊤ := by
    let : IsProbabilityMeasure L := hL
    exact measure_ne_top _
  constructor
  · intro v hv
    by_cases h : 0 ≤ v
    · have hle : L (Set.Ioi s) ≤ liminf (fun n => M n (Set.Ioi s)) atTop :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht isOpen_Ioi
      have hv' := (ENNReal.ofReal_lt_iff_lt_toReal h (hln _)).mpr hv
      filter_upwards [eventually_lt_of_lt_liminf (hv'.trans_le hle)] with n hn
      exact ((ENNReal.ofReal_lt_iff_lt_toReal h (hmn n _)).mp hn).le
    · exact Eventually.of_forall fun _ => le_trans (le_of_not_ge h) measureReal_nonneg
  · intro v hv
    have hle : limsup (fun n => M n (Set.Ici s)) atTop ≤ L (Set.Ici s) :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht isClosed_Ici
    have hv' := (ENNReal.lt_ofReal_iff_toReal_lt (hln _)).mpr hv
    filter_upwards [eventually_lt_of_limsup_lt (hle.trans_lt hv')] with n hn
    exact ((ENNReal.lt_ofReal_iff_toReal_lt (hmn n _)).mp hn).le

end Entrance
