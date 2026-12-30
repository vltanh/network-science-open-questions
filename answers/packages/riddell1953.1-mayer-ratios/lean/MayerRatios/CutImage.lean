module

public import MayerRatios.CutPhase
public import MayerRatios.SwitchInverse

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

open Set

private lemma upperWithOne : IsPreconnected (insert ((1:ℝ):ℂ) Switch.upper) := by
  have hu : IsPreconnected Switch.upper :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0:ℝ)).isPreconnected
  have ht : Tendsto (Switch.post 1) (𝓝[>] 0) (𝓝 ((1:ℝ):ℂ)) := by
    simpa only [Switch.post_zero] using ((Switch.continuous_post 1).tendsto 0).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  apply hu.subset_closure (subset_insert _ _)
  refine insert_subset (mem_closure_of_tendsto ht ?_) subset_closure
  filter_upwards [self_mem_nhdsWithin] with v hv
  change 0 < (Switch.post 1 v).im
  rwa [Switch.post_im]

private lemma image_mem (hc : CurveData κ u) (hb : Branch κ P r) (hz : 0 < z.im) :
    P z ∈ imageSide u := by
  let D := insert ((1:ℝ):ℂ) Switch.upper
  let F (w : ℂ) := u (P w).im + (P w).re
  have hx := hb.real 1 one_pos
  have hd : D ⊆ cut r := insert_subset (Or.inr (by
    rw [Complex.ofReal_re]
    exact (neg_lt_zero.mpr hb.pos).trans zero_lt_one)) (Switch.upper_cut r)
  have hP := hb.analytic.continuousOn.mono hd
  have hm : MapsTo (fun w => (P w).im) D (Ico 0 Real.pi) := by
    rintro w (rfl | hw)
    · simpa only [hx.1] using Set.left_mem_Ico.mpr Real.pi_pos
    exact ⟨(hb.strip w hw).1.le,(hb.strip w hw).2⟩
  have hF : ContinuousOn F D :=
    (hc.cont.comp (Complex.continuous_im.comp_continuousOn hP) hm).add
      (Complex.continuous_re.comp_continuousOn hP)
  have h₁ : 0 < F ((1:ℝ):ℂ) := by
    unfold F
    rw [hx.1]
    exact add_pos hc.start hx.2
  refine ⟨(hb.strip z hz).1,(hb.strip z hz).2,?_⟩
  by_contra! hn
  have h₀ : F z ≤ 0 := by unfold F; linarith
  obtain ⟨w,hw,he⟩ := upperWithOne.intermediate_value
    (show z ∈ D from mem_insert_of_mem _ hz) (mem_insert _ _) hF (show (0:ℝ) ∈
      Icc (F z) (F ((1:ℝ):ℂ)) from ⟨h₀,h₁.le⟩)
  rcases hw with rfl | hw
  · exact h₁.ne' he
  obtain ⟨hy,hπ⟩ := hb.strip w hw
  obtain ⟨x,_,he'⟩ := (negative hc hy hπ).mpr (by unfold F at he; linarith)
  have h : w = (x:ℂ) :=
    (activity_eq (hb.root w (Switch.upper_cut r hw))).symm.trans (activity_eq he')
  change 0 < w.im at hw
  rw [h,Complex.ofReal_im] at hw
  exact (lt_irrefl _) hw

private lemma side_preconnected (hc : CurveData κ u) : IsPreconnected (imageSide u) := by
  let D := Ioi (0:ℝ) ×ˢ Ioo (0:ℝ) Real.pi
  let f (p : ℝ × ℝ) := Switch.post (p.1-u p.2) p.2
  have hu : ContinuousOn (fun p => u p.2) D :=
    hc.cont.comp continuous_snd.continuousOn (fun _ hp => ⟨hp.2.1.le,hp.2.2⟩)
  have hf : ContinuousOn f D :=
    (Complex.continuous_ofReal.comp_continuousOn (continuous_fst.continuousOn.sub hu)).add
      ((Complex.continuous_ofReal.comp continuous_snd).continuousOn.mul continuousOn_const)
  have he : f '' D = imageSide u := by
    ext s
    constructor
    · rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
      change 0 < t at ht
      simp only [imageSide,mem_ofPred_eq,f,Switch.post_im,Switch.post_re]
      exact ⟨hy.1,hy.2,by linarith⟩
    rintro ⟨hy,hπ,hx⟩
    refine ⟨(s.re + u s.im,s.im),⟨show 0 < s.re + u s.im by linarith,hy,hπ⟩,?_⟩
    apply Complex.ext <;> simp [f]
  rw [← he]
  exact (isPreconnected_Ioi.prod isPreconnected_Ioo).image f hf

/-- The pressure maps the upper half-plane onto the region to the right of the arc. -/
theorem image (hc : CurveData κ u) (hb : Branch κ P r) :
    P '' {z : ℂ | 0 < z.im} = imageSide u := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact image_mem hc hb hz
  have ha : AnalyticOnNhd ℂ (P ∘ activity κ) (imageSide u) := by
    intro s hs
    have hu := imageUpper hc hs
    have hn : κ.β s ≠ 0 := by
      intro h
      simp [activity,h] at hu
    exact (hb.analytic _ (Or.inl (ne_of_gt hu))).comp (analyticActivity hn)
  have hi : 0 < Complex.I.im := by simp
  have h := Switch.localInverse (open_cut r) hb.analytic hb.root (Or.inl (ne_of_gt hi))
  have he := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id (side_preconnected hc)
    (image_mem hc hb hi) (h.mono fun _ hv => hv.2.2)
  intro s hs
  exact ⟨activity κ s,imageUpper hc hs,he hs⟩

end
end MayerRatios.Cut
