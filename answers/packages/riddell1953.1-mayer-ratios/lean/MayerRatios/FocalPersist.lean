module

public import MayerRatios.FocalLocal

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

private lemma vertical_positive {x e : ℝ} {A : ℂ → ℂ} (h : (A x).im = 0)
    (ha : AnalyticOnNhd ℂ A (vertical x '' Set.Icc 0 e))
    (hd : ∀ s ∈ vertical x '' Set.Icc 0 e, 0 < (deriv A s).re) :
    ∀ t ∈ Set.Ioc (0:ℝ) e, 0 < (A (vertical x t)).im := by
  have d (t : ℝ) (ht : t ∈ Set.Icc 0 e) :
      HasDerivAt (fun y => (A (vertical x y)).im) (deriv A (vertical x t)).re t := by
    have hq := (ha _ ⟨_, ht, rfl⟩).differentiableAt.hasDerivAt
    have hp : HasDerivAt (fun z : ℂ => (x:ℂ) + z * I) I (t:ℂ) := by
      simpa using (((hasDerivAt_id' (t:ℂ)).mul_const I).const_add (x:ℂ))
    simpa [Function.comp_def, vertical] using ((hq.comp (t:ℂ) hp).mul_const (-I)).real_of_complex
  have hm : StrictMonoOn (fun y => (A (vertical x y)).im) (Set.Icc 0 e) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy =>
      (d y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy' := interior_subset hy
    rw [(d y hy').deriv]
    exact hd _ ⟨_, hy', rfl⟩
  intro t ht
  simpa [vertical,h] using hm ⟨le_rfl, ht.1.le.trans ht.2⟩ ⟨ht.1.le,ht.2⟩ ht.1

private lemma margin {K : Set ℂ} {g : ℂ → ℝ} (hk : IsCompact K) (hn : K.Nonempty)
    (hc : ContinuousOn g K) (hp : ∀ z ∈ K, 0 < g z) :
    ∃ α : ℝ, 0 < α ∧ ∀ z ∈ K, α ≤ g z := by
  obtain ⟨z, hz, h⟩ := hk.exists_isMinOn hn hc
  exact ⟨g z, hp z hz, fun _ hw => h hw⟩

private theorem approximate {b x e ε : ℝ} {K : Set ℂ}
    (hb : b ∈ Set.Icc (3:ℝ) 6) (hx : 0 < x) (he : 0 < e)
    (ha : 0 < (change b x).re)
    (hs : ∀ y ∈ Set.Icc (0:ℝ) e, factor b (vertical x y) ≠ 0 ∧
      0 < (deriv (change b) (vertical x y)).re)
    (hK : IsCompact K) (hu : ∀ s ∈ K, factor b s ≠ 0 ∧ 0 < (change b s).im)
    (hj : vertical x e ∈ K) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ →
      ∃ (R : ℝ) (A : ℂ → ℂ), x ∈ Set.Ioo 0 R ∧ (A x).re ∈ Set.Ioo 0 R ∧
        RealInverse f A R ∧ AnalyticOnNhd ℂ A (vertical x '' Set.Icc 0 e ∪ K) ∧
        (∀ s ∈ K, 0 < (A s).im ∧ ‖deriv A s - deriv (change b) s‖ < ε) ∧
        ∀ y ∈ Set.Ioc (0:ℝ) e, 0 < (A (vertical x y)).im := by
  let I := vertical x '' Set.Icc 0 e
  have hm : (x:ℂ) ∈ I := ⟨0, ⟨le_rfl, he.le⟩, by simp [vertical]⟩
  have hv : IsCompact I := isCompact_Icc.image (by unfold vertical; fun_prop)
  have hv' (w : ℂ) (hw : w ∈ I) : factor b w ≠ 0 ∧ 0 < (deriv (change b) w).re := by
    obtain ⟨y, hy, rfl⟩ := hw
    exact hs y hy
  have hn (w : ℂ) (hw : w ∈ I ∪ K) : factor b w ≠ 0 :=
    hw.elim (fun h => (hv' _ h).1) (fun h => (hu _ h).1)
  have ha' : AnalyticOnNhd ℂ (change b) (I ∪ K) :=
    fun z hz => analyticAt_id.div (analytic_factor _ _) (hn z hz)
  obtain ⟨α, hα, hi⟩ := margin hK ⟨_, hj⟩
    (continuous_im.comp_continuousOn (ha'.continuousOn.mono Set.subset_union_right))
    (fun _ h => (hu _ h).2)
  obtain ⟨β, hβ, hd⟩ := margin hv ⟨_, hm⟩
    (continuous_re.comp_continuousOn (ha'.deriv.continuousOn.mono Set.subset_union_left))
    (fun _ h => (hv' _ h).2)
  obtain ⟨R, hR⟩ := exists_gt (max 1 (max x (2 * (change b x).re)))
  obtain ⟨h₀, hh⟩ := max_lt_iff.mp hR
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hh
  have hμ := lt_min (lt_min ha hε) (lt_min hα hβ)
  obtain ⟨δ, hδ, h⟩ := inverse_on_compact hb h₀.le hμ (hv.union hK) hn
  refine ⟨δ, hδ, ?_⟩
  intro f hf hδ'
  obtain ⟨A, hA, hB, hw⟩ := h f hf hδ'
  have hx' : x ∈ Set.Ioo 0 R := ⟨hx, h₁⟩
  refine ⟨R, A, hx', ?_, hA, hB, ?_, ?_⟩
  · have hxx := (lt_min_iff.mp (lt_min_iff.mp (hw _ (Or.inl hm)).1).1).1
    have ht := abs_lt.mp ((abs_re_le_norm _).trans_lt hxx)
    rw [sub_re] at ht
    exact ⟨by linarith, by linarith⟩
  · intro s h'
    obtain ⟨h₃,h₄⟩ := hw s (Or.inr h')
    have h₅ := (lt_min_iff.mp (lt_min_iff.mp h₃).2).1
    have ht := abs_lt.mp ((abs_im_le_norm _).trans_lt (h₅.trans_le (hi s h')))
    simp only [sub_im,Function.comp_apply] at ht
    exact ⟨by linarith,(lt_min_iff.mp (lt_min_iff.mp h₄).1).2⟩
  apply vertical_positive (hA.real x (Set.Ioo_subset_Icc_self hx'))
    (hB.mono Set.subset_union_left)
  intro w hw'
  have h₅ := (lt_min_iff.mp (lt_min_iff.mp (hw w (Or.inl hw')).2).2).2
  have ht := abs_lt.mp ((abs_re_le_norm _).trans_lt (h₅.trans_le (hd w hw')))
  simp only [sub_re,Function.comp_apply] at ht
  linarith

theorem persist {b x e : ℝ} {K : Set ℂ} {c : ℂ} (hb : b ∈ Set.Icc (3:ℝ) 6)
    (h : Route b x e K c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ →
      ∃ (R : ℝ) (A : ℂ → ℂ) (U : Set ℂ) (a : ℂ),
        x ∈ Set.Ioo 0 R ∧ (A x).re ∈ Set.Ioo 0 R ∧ RealInverse f A R ∧
        AnalyticOnNhd ℂ A U ∧ IsPreconnected U ∧ a ∈ U ∧
        (∀ s ∈ U, 0 < (A s).im) ∧ (∀ y ∈ Set.Ioc (0:ℝ) e, vertical x y ∈ U) ∧
        deriv A a = 0 ∧ deriv (deriv A) a ≠ 0 := by
  have hc := h.upper c h.endpoint
  have ha : AnalyticAt ℂ (change b) c := analyticAt_id.div (analytic_factor _ _) hc.1
  have hs := ((analytic_factor b c).continuousAt.eventually_ne hc.1).and
    (((continuous_im.tendsto _).comp ha.continuousAt).eventually (eventually_gt_nhds hc.2))
  obtain ⟨r, ε, hr, hε, hv, hz⟩ := simpleStable (V := {s | factor b s ≠ 0 ∧
    0 < (change b s).im}) ha.deriv h.critical h.simple hs
  have hk := h.compact.union (isCompact_closedBall c r)
  have hu (w : ℂ) (hw : w ∈ K ∪ closedBall c r) : factor b w ≠ 0 ∧ 0 < (change b w).im :=
    hw.elim (h.upper w) (fun hw' => hv hw')
  obtain ⟨δ, hδ, hp⟩ := approximate hb h.starts h.rises h.anchor h.slope hk hu
    (Or.inl h.joined) hε
  refine ⟨δ, hδ, ?_⟩
  intro f hf hd
  obtain ⟨R,A,hx,hA,hR,ha',hh,hi⟩ := hp f hf hd
  obtain ⟨a,hm,h₁,h₂⟩ := hz (deriv A) (fun z h => (ha' z (Or.inr (Or.inr h))).deriv)
    (fun z h => (hh z (Or.inr h)).2)
  let U := vertical x '' Set.Ioc 0 e ∪ (K ∪ closedBall c r)
  refine ⟨R,A,U,a,hx,hA,hR,ha'.mono (Set.union_subset_union_left _ ?_),
    ?_,Or.inr (Or.inr hm),?_,fun y hy => Or.inl ⟨y,hy,rfl⟩,h₁,h₂⟩
  · exact Set.image_mono Set.Ioc_subset_Icc_self
  · have hp' : Continuous (vertical x) := by unfold vertical; fun_prop
    exact IsPreconnected.union (vertical x e) ⟨e,⟨h.rises,le_rfl⟩,rfl⟩ (Or.inl h.joined)
      (isPreconnected_Ioc.image _ hp'.continuousOn)
      (IsPreconnected.union c h.endpoint (mem_closedBall_self hr.le) h.connected
        (convex_closedBall c r).isPreconnected)
  rintro z (⟨y, hy, rfl⟩ | hw)
  · exact hi y hy
  exact (hh z hw).1

end
end MayerRatios.Focal
