module

public import MayerRatios.BarrierDomRegular

@[expose] public section

namespace MayerRatios.Barrier.Dominance

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {h p d : ℝ} {z s a q : ℂ}

private lemma term {b x y : ℂ} {U : ℝ} (hb : ‖b‖ ≤ U)
    (hq : 1 ≤ ‖q‖) (hx : ‖q‖/2 ≤ ‖x‖) (hy : ‖q‖/2 ≤ ‖y‖) :
    ‖b / (x*y)‖ ≤ 8*U / (1+q.im^2) := by
  have hx' : 0 < ‖x‖ := by linarith
  have hy' : 0 < ‖y‖ := by linarith
  have hU := (norm_nonneg _).trans hb
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm q) 2
  rw [sq_abs] at h₁
  have h₂ := mul_le_mul hx hy (by positivity) hx'.le
  have h₃ : 1+q.im^2 ≤ 8*(‖x‖*‖y‖) := by
    nlinarith only [h₁,h₂,hq]
  rw [norm_div,norm_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul hb h₃ (by positivity) hU).trans_eq (by ring)

private lemma far_bound {c M N U : ℝ} (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hz : ‖z‖ ≤ M) (hs : ‖s‖ ≤ N) (hA : ‖amplitude h p z s * (s-a)‖ ≤ U)
    (hc : 1 ≤ c) (hc' : 2*N < c) (hc'' : 2*‖a‖ ≤ c) (hc₀ : 2*(M*Real.exp (2*|d|)) ≤ c)
    (hq : d ≤ q.re) (hqc : c ≤ ‖q‖) :
    ‖rational h p z s a q‖ ≤ 8*(M+‖a‖+U) / (1+q.im^2) := by
  have hq' := hc.trans hqc
  have h₁ : ‖q‖/2 ≤ ‖q‖ := by linarith
  have h₂ : ‖q‖/2 ≤ ‖q-s‖ := by
    linarith only [hs,hc',hqc,norm_sub_norm_le q s]
  have h₃ : ‖q‖/2 ≤ ‖q-a‖ := by
    linarith only [hc'',hqc,norm_sub_norm_le q a]
  have h₄ : ‖q‖/2 ≤ ‖H h p z q‖ := by
    have hb : ‖z*B h p q‖ ≤ M*Real.exp (2*|d|) := by
      rw [norm_mul]
      exact mul_le_mul hz (B_bound hh hw hp hp' hq) (norm_nonneg _) ((norm_nonneg _).trans hz)
    unfold H
    linarith only [hb,hc₀,hqc,norm_sub_norm_le q (z*B h p q)]
  unfold rational
  exact (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (term hz hq' h₁ h₄)
      (term le_rfl hq' h₁ h₃))) (term hA hq' h₂ h₃)).trans_eq (by ring))

variable {P : ℂ → ℂ}

private lemma rational_cont (hc : ContinuousAt P z) (hs : Single h p z (P z) d)
    (hd : d ≠ 0) (ha : a.re < d) (hq : q.re = d) :
    ContinuousAt (fun t : ℂ × ℂ => rational h p t.1 (P t.1) a t.2) (z,q) := by
  have hq₀ : q ≠ 0 := fun h => hd (hq.symm.trans (congrArg Complex.re h))
  have hqs : q ≠ P z := fun h => hs.inside.ne (hq.symm.trans (congrArg Complex.re h))
  have hqa : q ≠ a := fun h => ha.ne (hq.symm.trans (congrArg Complex.re h)).symm
  have h₁ : ContinuousAt (fun t : ℂ × ℂ => H h p t.1 t.2) (z,q) := by
    unfold H B
    fun_prop
  have hp : ContinuousAt (fun t : ℂ × ℂ => P t.1) (z,q) := hc.comp continuousAt_fst
  have hA := amplitude_cont hc (root_ne hs.nonzero hs.root) hs.simple
  have h₂ : ContinuousAt (fun t : ℂ × ℂ => amplitude h p t.1 (P t.1)) (z,q) :=
    hA.comp (g := fun w => amplitude h p w (P w)) (x := (z,q)) continuousAt_fst
  have h₃ : ContinuousAt (fun t : ℂ × ℂ => t.2 - a) (z,q) := by fun_prop
  exact ((continuousAt_fst.div (continuousAt_snd.mul h₁)
    (mul_ne_zero hq₀ (no_other hs hq.ge hqs))).sub
    (continuousAt_const.div (continuousAt_snd.mul h₃)
      (mul_ne_zero hq₀ (sub_ne_zero.mpr hqa)))).sub
      ((h₂.mul (hp.sub continuousAt_const)).div ((continuousAt_snd.sub hp).mul h₃)
        (mul_ne_zero (sub_ne_zero.mpr hqs) (sub_ne_zero.mpr hqa)))

private lemma near_bound (hc : ContinuousAt P z) (hs : Single h p z (P z) d)
    (hd : d ≠ 0) (ha : a.re < d) (c : ℝ) :
    ∃ M : ℝ, ∀ᶠ w in 𝓝 z, ∀ q : ℂ, q.re = d → ‖q‖ ≤ c →
      ‖rational h p w (P w) a q‖ ≤ M / (1+q.im^2) := by
  let K := Metric.closedBall (0:ℂ) c ∩ {q : ℂ | q.re = d}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_eq Complex.continuous_re continuous_const)
  let D := fun t : ℂ × ℂ => ‖rational h p t.1 (P t.1) a t.2‖*(1+t.2.im^2)
  have hD : ∀ q ∈ K, ContinuousAt D (z,q) := by
    intro q hq
    exact (rational_cont hc hs hd ha hq.2).norm.mul (by fun_prop)
  have hc' : ContinuousOn (fun q => D (z,q)) K := fun q hq =>
    ((hD q hq).comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨M,hM⟩ := hk.bddAbove_image hc'
  have hnear : ∀ᶠ w in 𝓝 z, ∀ q ∈ K, D (w,q) < M+1 := by
    apply compact_transfer hk
    intro q hq
    rw [← nhds_prod_eq]
    exact (hD q hq).tendsto.eventually (eventually_lt_nhds
      ((show D (z,q) ≤ M from hM (Set.mem_image_of_mem _ hq)).trans_lt (lt_add_one _)))
  refine ⟨M+1,?_⟩
  filter_upwards [hnear] with w hw
  intro q hq hq'
  exact (le_div_iff₀ (by positivity)).mpr (hw q ⟨by simpa,hq⟩).le

/-- The inversion lines and the high horizontal sides share a uniform integrable bound. -/
lemma uniform_bound (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hc : ContinuousAt P z) (hsg : ∀ᶠ w in 𝓝 z, Single h p w (P w) d)
    (hd : d ≠ 0) (ha : a.re < d) :
    ∃ c C : ℝ, d < c ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ w in 𝓝 z, ‖w‖ < c ∧ (P w).re < c ∧
      ∀ q : ℂ, d ≤ q.re → (q.re = d ∨ c ≤ ‖q‖) →
        ‖regular h p w (P w) a q‖ ≤ C / (1+q.im^2) := by
  have hs := hsg.self_of_nhds
  have hA := amplitude_cont hc (root_ne hs.nonzero hs.root) hs.simple
  let M := ‖z‖ + 1
  let N := ‖P z‖ + 1
  let U := ‖amplitude h p z (P z) * (P z-a)‖ + 1
  have hex : ∀ᶠ c : ℝ in atTop, d < c ∧ 1 ≤ c ∧ M < c ∧ 2*N < c ∧
      2*‖a‖ ≤ c ∧ 2*(M*Real.exp (2*|d|)) ≤ c :=
    (eventually_gt_atTop _).and ((eventually_ge_atTop _).and ((eventually_gt_atTop _).and
      ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _)))))
  obtain ⟨c,hdc,hc₁,hc₂,hc₃,hc₄,hc₅⟩ := hex.exists
  obtain ⟨K,hK⟩ := near_bound hc hs hd ha c
  have h₀ : 0 < 8*(M+‖a‖+U) := by unfold M U; positivity
  refine ⟨c,max K (8*(M+‖a‖+U)),hdc,zero_lt_one.trans_le hc₁,h₀.trans_le (le_max_right _ _),?_⟩
  have hU : ∀ᶠ w in 𝓝 z, ‖amplitude h p w (P w) * (P w-a)‖ < U :=
    (hA.mul (hc.sub continuousAt_const)).norm.tendsto.eventually
      (eventually_lt_nhds (lt_add_one _))
  filter_upwards [hsg,hK,hU,(continuous_norm.tendsto z).eventually
    (eventually_lt_nhds (lt_add_one _)),hc.norm.tendsto.eventually
    (eventually_lt_nhds (lt_add_one _))] with w hsw hkw huw hmw hnw
  have hn : ‖P w‖ < c := by change ‖P w‖ < N at hnw; linarith [norm_nonneg (P w)]
  refine ⟨hmw.trans hc₂,(Complex.re_le_norm _).trans_lt hn,?_⟩
  intro q hq he
  have hq₀ : q ≠ 0 := by
    intro h
    rcases he with hd'|hc'
    · exact hd (hd'.symm.trans (congrArg Complex.re h))
    rw [h,norm_zero] at hc'
    linarith
  have hqs : q ≠ P w := by
    intro h
    subst q
    exact he.elim (fun hd' => hsw.inside.ne hd'.symm) hn.not_ge
  rw [regular_eq hsw ha hq hq₀ hqs]
  rcases le_or_gt c ‖q‖ with hqc|hqc
  · exact (far_bound hh hw hp hp' hmw.le hnw.le huw.le hc₁ hc₃ hc₄ hc₅ hq hqc).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  exact (hkw q (he.resolve_right hqc.not_ge) hqc.le).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

end
end MayerRatios.Barrier.Dominance
