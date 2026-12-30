module

public import MayerRatios.BarrierRegular

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Set Metric

variable {h p : ℝ} {z : ℂ} {f g : ℂ → ℂ}

lemma opening (hf : AnalyticAt ℂ f z) (he : ∀ᶠ w in 𝓝 z, H h p w (f w) = 0) :
    𝓝 (f z) ≤ map f (𝓝 z) := by
  refine hf.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hc => ?_
  obtain ⟨w,⟨hw,he'⟩,hne⟩ := (((hc.and he).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] z, w ≠ z)).exists
  rw [hw] at he'
  exact hne ((activity_eq he').symm.trans (activity_eq he.self_of_nhds))

lemma no_translation (hf : AnalyticAt ℂ f z)
    (he : ∀ᶠ w in 𝓝 z, H h p w (f w) = 0) (he' : ∀ᶠ w in 𝓝 z, H h p w (g w) = 0)
    (v : ℂ) (hv : ∀ᶠ w in 𝓝 z, f w - g w = v) : v = 0 := by
  let T := fun s => (s-v) * B h p s - s * B h p (s-v)
  have hA : AnalyticOnNhd ℂ T univ := fun w _ =>
    ((analyticAt_id.sub analyticAt_const).mul (analyticB h p w)).sub
      (analyticAt_id.mul ((analyticB h p (w-v)).comp (f := fun u => u-v) (analyticAt_id.sub analyticAt_const)))
  have h0 : T =ᶠ[𝓝 (f z)] fun _ => 0 := by
    apply Eventually.filter_mono (opening hf he)
    apply eventually_map.mpr
    filter_upwards [he,he',hv] with w hw hw' h'
    change (f w-v) * B h p (f w) - f w * B h p (f w-v) = 0
    rw [show f w-v = g w by rw [← h']; ring]
    exact sub_eq_zero.mpr (calc
      _ = w * B h p (g w) * B h p (f w) := congrArg (· * B h p (f w)) (sub_eq_zero.mp hw')
      _ = w * B h p (f w) * B h p (g w) := by ring
      _ = _ := congrArg (· * B h p (g w)) (sub_eq_zero.mp hw).symm)
  have h := hA.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ _) h0 (mem_univ 0)
  simpa [T] using h

lemma not_tied (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (he : ∀ᶠ w in 𝓝 z, H h p w (f w) = 0) (he' : ∀ᶠ w in 𝓝 z, H h p w (g w) = 0)
    (hne : f z ≠ g z) : ¬ ∀ᶠ w in 𝓝 z, (f w).re = (g w).re := by
  intro hd
  rcases (hf.sub hg).eventually_constant_or_nhds_le_map_nhds with hc|ho
  · exact hne (sub_eq_zero.mp (no_translation hf he he' _ hc))
  have ha : ∀ᶠ w in 𝓝 (f z - g z), w.re = 0 :=
    by
      apply Eventually.filter_mono ho
      apply eventually_map.mpr
      filter_upwards [hd] with w hw
      simp [hw]
  obtain ⟨r,hr,hr'⟩ := eventually_nhds_iff_ball.mp ha
  have hm : f z - g z + (r/2:ℝ) ∈ ball (f z - g z) r := by
    simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hb := hr' _ hm
  rw [Complex.add_re,ha.self_of_nhds,Complex.ofReal_re] at hb
  linarith

lemma tie_neighbourhood (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (he : ∀ᶠ w in 𝓝 z, H h p w (f w) = 0) (he' : ∀ᶠ w in 𝓝 z, H h p w (g w) = 0)
    (hne : f z ≠ g z) :
    ∃ C : Set ℂ, IsNowhereDense C ∧ ∀ᶠ w in 𝓝 z, (f w).re = (g w).re → w ∈ C := by
  have hh := hf.eventually_analyticAt.and (hg.eventually_analyticAt.and
    (he.eventually_nhds.and (he'.eventually_nhds.and
      ((hf.continuousAt.sub hg.continuousAt).eventually_ne (sub_ne_zero.mpr hne)))))
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.eventually_iff.mp hh
  let C := {w | w ∈ closedBall z r ∧ (f w).re = (g w).re}
  refine ⟨C,?_,(eventually_mem_set.mpr (closedBall_mem_nhds z hr)).mono fun w hw e => ⟨hw,e⟩⟩
  have hc : IsClosed C := isClosed_closedBall.isClosed_eq
    (fun w hw => (Complex.continuous_re.continuousAt.comp (hu hw).1.continuousAt).continuousWithinAt)
    (fun w hw => (Complex.continuous_re.continuousAt.comp (hu hw).2.1.continuousAt).continuousWithinAt)
  apply hc.isNowhereDense_iff.mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨ha,hb,hc,hd,hn⟩ := hu (interior_subset hw).1
  exact not_tied ha hb hc hd (sub_ne_zero.mp hn)
    ((eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hw)).mono fun _ h' => h'.2)

def ties (h p : ℝ) := {q : ℂ × ℂ | B h p q.1 ≠ 0 ∧ B h p q.2 ≠ 0 ∧
  critical h p q.1 ≠ 0 ∧ critical h p q.2 ≠ 0 ∧
  activity h p q.1 = activity h p q.2 ∧ q.1 ≠ q.2 ∧ q.1.re = q.2.re}

lemma ties_meagre (h p : ℝ) :
    IsMeagre ((fun q : ℂ × ℂ => activity h p q.1) '' ties h p) := by
  apply meagre_projection
  rintro ⟨s,t⟩ ⟨hbs,hbt,hcs,hct,he,hne,_⟩
  change activity h p s = activity h p t at he
  obtain ⟨f,ha,hf,hr⟩ := activity_branch hbs hcs
  obtain ⟨g,hb,hg,hs⟩ := activity_branch hbt hct
  have eq : f (activity h p s) ≠ g (activity h p s) := by
    rw [hf.self_of_nhds,he,hg.self_of_nhds]
    exact hne
  rw [← he] at hb hs
  obtain ⟨C,hC,hC'⟩ := tie_neighbourhood ha hb hr hs eq
  refine ⟨C,hC,?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hf,
    continuous_snd.continuousAt.eventually hg,
    ((analyticActivity hbs).continuousAt.comp continuous_fst.continuousAt).eventually hC']
    with q hq hq' hh hqt
  apply hh
  obtain ⟨_,_,_,_,he',_,ht⟩ := hqt
  simp only [Function.comp_apply]
  rw [hq,he',hq',ht]

end
end MayerRatios.Barrier
