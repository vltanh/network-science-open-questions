module

public import Entrance.Support

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

theorem peak_gap [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) {s : ℝ} (hs : 0 < s)
    (t : ℝ) :
    μ.real {ω | s ≤ peak (basePath B t) (1/2) ω} <
      μ.real {ω | s ≤ peak (basePath B t) 1 ω} := by
  let A (u : ℝ) := {ω | s ≤ peak (basePath B t) u ω}
  let T₀ := tube B t (3*s/2) (s/8)
  have ht : MeasurableSet T₀ := by
    rw [show T₀ = _ from inside_eq h t (3*s/2) (s/8)]
    exact (measurable_inside ..).preimage h.measurableB
  have hd : Disjoint (A (1/2)) T₀ := by
    apply Set.disjoint_left.mpr
    intro ω hω hg
    have h' : peak (basePath B t) (1/2) ω ≤ 7*s/8 := by
      refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1/2)).image _) ?_
      rintro _ ⟨w,hw,rfl⟩
      have hb := (abs_lt.mp (hg w ⟨hw.1,by linarith [hw.2]⟩)).2
      nlinarith [mul_le_mul_of_nonneg_left hw.2 hs.le]
    exact not_le.mpr (by linarith : 7*s/8 < s) (le_trans hω h')
  have he : A (1/2) ∪ T₀ ⊆ A 1 := by
    rintro ω (hw|hw)
    · change s ≤ peak (basePath B t) (1/2) ω at hw
      change s ≤ peak (basePath B t) 1 ω
      apply le_trans hw
      exact csSup_le_csSup (bounded_base h ω _ _) ((Set.nonempty_Icc.mpr
        (by norm_num : (0:ℝ) ≤ 1/2)).image _) (Set.image_mono (Set.Icc_subset_Icc_right
          (by norm_num : (1:ℝ)/2 ≤ 1)))
    · have hb := (abs_lt.mp (hw 1 ⟨zero_le_one,le_rfl⟩)).1
      exact le_trans (by linarith : s ≤ basePath B t ω 1)
        (le_csSup (bounded_base h ω _ _) ⟨1,⟨zero_le_one,le_rfl⟩,rfl⟩)
  have hh := measureReal_mono (μ := μ) he
  rw [measureReal_union hd ht] at hh
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (support h t (3*s/2) (s/8) (by positivity))) hh

theorem terminal [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) (s t : ℝ) (hu : 0 < u) :
    normalTail ((s+t*u-u^2/2)/Real.sqrt u) ≤ μ.real {ω | s ≤ peak (basePath B t) u ω} := by
  rw [show s+t*u-u^2/2 = s-u^2/2+t*u by ring, ← line_tail h t _ hu]
  refine measureReal_mono ?_
  intro ω hω
  have hz : s-u^2/2 < line B t ω u := hω
  unfold line at hz
  exact le_trans (by unfold basePath; linarith : s ≤ basePath B t ω u)
    (le_csSup (bounded_base h ω t u) ⟨u,⟨hu.le,le_rfl⟩,rfl⟩)

theorem facts [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) {s : ℝ} (hs : 0 < s)
    (t : ℝ) : BrownianFacts s t (fun u => μ.real {ω | s ≤ peak (basePath B t) u ω}) := by
  refine ⟨fun _ hu => base_continuity h hs t hu, peak_gap h hs t, ?_,
    fun _ hu => terminal h s t hu.1, ?_, ?_⟩
  · obtain ⟨K,_,hK⟩ := survivalTestBound s t hs
    exact sub_pos.mp (((Real.exp_pos _).trans_le (hK 2 (by norm_num))).trans_le
      (survival h hs t (by norm_num)))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu using survival h hs t hu
  · simpa only [zero_mul, add_zero] using (reflection h hs t 0).2

end Wiener

open Wiener

/-- At every positive level the hitting law has the Wiener estimates,
positive probability in a time interval and no atom at a fixed time. See `lem:wiener`. -/
theorem wienerLaw (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) (s t : ℝ) (hs : 0 < s) :
    let p := fun u => μ.real {ω | s ≤ peak (basePath B t) u ω}
    BrownianFacts s t p ∧ WienerCrossings μ B s t (p 1) ∧
    ∀ u : ℝ, 0 < u → μ.real {ω | s < peak (basePath B t) u ω} = p u := by
  have h := pureLaw hm hc hb
  refine ⟨facts h hs t, ⟨?_,rfl,support h t⟩,?_⟩
  · intro a
    refine ⟨?_,fun ε _ => (reflection h hs a ε).1⟩
    simpa only [zero_mul, add_zero] using (reflection h hs a 0).2
  · intro u hu
    apply measureReal_congr
    filter_upwards [avoids_level h hs t hu] with ω hω
    exact lt_iff_le_and_ne.trans (and_iff_left hω.symm)

end Entrance
