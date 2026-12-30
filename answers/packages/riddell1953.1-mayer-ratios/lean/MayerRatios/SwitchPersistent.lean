module

public import MayerRatios.RodsIsolate

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Holomorphic zeros persist locally in jointly continuous families. -/
lemma persistent {E : Type} [TopologicalSpace E] [FrechetUrysohnSpace E]
    {f : E → ℂ → ℂ} (hf : Continuous (fun p : E × ℂ => f p.1 p.2))
    (hd : ∀ b, Differentiable ℂ (f b)) {b : E} {v w : ℂ}
    (hn : f b v ≠ 0) (he : f b w = 0) {U : Set ℂ} (ho : IsOpen U) (hu : w ∈ U) :
    ∀ᶠ r in 𝓝 b, ∃ t ∈ U, f r t = 0 := by
  by_contra h
  have hc : b ∈ closure {r | ¬ ∃ t ∈ U, f r t = 0} :=
    mem_closure_iff_frequently.mpr (not_eventually.mp h)
  obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp hc
  refine Rods.isolated (F := fun m => f (s m)) (hd _) hn ho ?_ ?_ hu he
  · exact Eventually.of_forall fun m => ⟨hd _, fun t ht ht' => hs m ⟨t,ht,ht'⟩⟩
  intro z
  have h' : Tendsto (fun x : ℕ × ℂ => (s x.1,x.2)) (atTop ×ˢ 𝓝 z) (𝓝 (b,z)) :=
    (hl.comp tendsto_fst).prodMk_nhds tendsto_snd
  exact (hf.tendsto _).comp h'

lemma right_sign {f : ℝ → ℂ} {d : ℂ} {b : ℝ} (hd : HasDerivAt f d b)
    (hb : (f b).re = 0) (hs : 0 < d.re) :
    ∀ᶠ t in 𝓝 b, (0 < (f t).re ↔ b < t) := by
  have hr : HasDerivAt (fun x => (f x).re) d.re b :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt b hd
  have hl := (hasDerivAt_iff_tendsto_slope.mp hr).eventually (eventually_gt_nhds hs)
  filter_upwards [eventually_nhdsWithin_iff.mp hl] with t ht
  rcases eq_or_ne t b with rfl|hn
  · simp [hb]
  have h := ht hn
  rw [slope_def_field,hb,sub_zero,div_pos_iff] at h
  rcases h with ⟨h,k⟩|⟨h,k⟩
  · exact iff_of_true h (sub_pos.mp k)
  exact iff_of_false h.not_gt (sub_neg.mp k).not_gt

end
end MayerRatios.Switch
