module

public import Entrance.ForwardSort
public import Entrance.ForwardCover
public import Entrance.ForwardCompact

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace Entrance

namespace Forward

/-- The passage increments recover the excursion lengths. See `lem:excursions`. -/
theorem sampleExcursions (f : ℝ → ℝ) (hf : RegularPath f) (T : ℕ → ℝ) (k : ℕ → ℕ)
    (hT : Tendsto T atTop atTop) (hk : ∀ i, 0 < k i)
    (hm : Tendsto (fun i => T i / k i) atTop (𝓝 0)) (z : MassSpace)
    (hz : Tendsto (fun i => sample (T i) (k i) (passage f)) atTop (𝓝 z)) :
    Excursions f z := by
  constructor
  · intro i
    refine ge_of_tendsto (sample_rank_limit hz i) ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    exact rank_nonneg _ (increment_nonneg hf hn) i
  intro i r hr
  refine ⟨excursions_of_rank hf hT hm hz hr,?_⟩
  rintro ⟨a,b,ha,he⟩
  exact rank_of_excursions hf hT hk hm hz hr ha he

theorem excursionsUnique (f : ℝ → ℝ) (z w : MassSpace) (hz : Excursions f z)
    (hw : Excursions f w) : z = w := by
  apply lp.ext
  funext i
  rcases lt_trichotomy (z i) (w i) with h|he|h
  · obtain ⟨r,h₁,h₂⟩ := exists_between h
    have hr := (hz.1 i).trans_lt h₁
    exact ((not_lt.mpr h₁.le) ((hz.2 i r hr).mpr ((hw.2 i r hr).mp h₂))).elim
  · exact he
  obtain ⟨r,h₁,h₂⟩ := exists_between h
  have hr := (hw.1 i).trans_lt h₁
  exact ((not_lt.mpr h₁.le) ((hw.2 i r hr).mpr ((hz.2 i r hr).mp h₂))).elim

end Forward

end Entrance
