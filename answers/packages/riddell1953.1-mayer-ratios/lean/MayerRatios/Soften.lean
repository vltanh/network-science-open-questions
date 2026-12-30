module

public import MayerRatios.SoftenLimit

@[expose] public section

namespace MayerRatios.Soft

open Finset Filter Topology MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

/-- Every rate between that of f and the free tree limit is attained by a
positive scalar multiple of f. -/
lemma attained {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    {a : ℝ} (ha : growth f ≤ a) (he : a < Real.exp 1) :
    ∃ t ∈ Set.Ioc (0:ℝ) 1, growth (fun x => t * f x) = a := by
  let F := fun t : ℝ => growth (fun x => t * f x)
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,ht,hu⟩ := (h.and ((growth_zero hd hf).eventually (eventually_gt_nhds he))).exists
  have hs : Set.Icc t 1 ⊆ Set.Ioc 0 1 := fun y hy => ⟨ht.1.trans_le hy.1,hy.2⟩
  have hc : ContinuousOn F (Set.Icc t 1) := (growth_continuous hd hf).mono hs
  have h₁ : F 1 ≤ a := by simpa [F] using ha
  obtain ⟨s,h₀,h₂⟩ := intermediate_value_Icc' ht.2 hc (show a ∈ Set.Icc (F 1) (F t)
    from ⟨h₁,hu.le⟩)
  exact ⟨s,hs h₀,h₂⟩

end
end MayerRatios.Soft

namespace MayerRatios

open Filter Topology

/-- Growth changes continuously when the interaction is softened. -/
theorem soften {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let F := fun t : ℝ => growth (fun x => t * f x)
    ContinuousOn F (Set.Ioc 0 1) ∧ Tendsto F (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
  exact ⟨Soft.growth_continuous hd hf,Soft.growth_zero hd hf⟩

namespace Soft

/-- The exact range is realized in dimension one. -/
theorem growthRange
    (hStrict : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f →
      let u := rooted f
      let h := (3/2-u 2) / Real.exp 1^2 + (2*u 2-u 3-1/3) / Real.exp 1^3
      0 < h ∧ growth f ≤ Real.exp (1-h) ∧ growth f < Real.exp 1) :
    {a : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ a = growth f} =
      Set.Ico (Real.exp 1 / 2) (Real.exp 1) := by
  ext a
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨(radiusInterval (by decide) hf).1,(hStrict (by decide) hf).2.2⟩
  · rintro ⟨ha,he⟩
    obtain ⟨hf,_,_,h₁⟩ := hardRods (show (0:ℝ) < 1 from zero_lt_one)
    obtain ⟨t,ht,h₂⟩ := attained (by decide) hf (h₁.le.trans ha) he
    exact ⟨_,scaled hf ht,h₂.symm⟩

end Soft
end MayerRatios
