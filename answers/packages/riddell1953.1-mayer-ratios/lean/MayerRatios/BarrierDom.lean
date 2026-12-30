module

public import MayerRatios.BarrierDomBound
public import MayerRatios.BarrierDomContour

@[expose] public section

namespace MayerRatios.Barrier.Dominance

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {h p d : ℝ} {z s a : ℂ} {P : ℂ → ℂ}

private lemma error_bound {C K δ L : ℝ}
    (ha : a.re < d) (hs : d+δ ≤ s.re)
    (hA : ‖1-amplitude h p z s‖ ≤ K)
    (hr : ‖residual h p z s a L‖ ≤ C * Real.exp (d*L))
    (hCK : 0 ≤ C+K) (hL : 0 < L) :
    ‖Complex.exp (-s*L) * Z h p L z - amplitude h p z s‖ ≤
      (C+K) * Real.exp (-δ*L) := by
  let A := amplitude h p z s
  have he : Complex.exp (-s*L) * Z h p L z - A =
      Complex.exp (-s*L) * (residual h p z s a L + (1-A) * Complex.exp (a*L)) := by
    unfold residual A
    rw [sub_add_cancel,mul_sub,← mul_assoc,mul_comm _ (amplitude h p z s),
      mul_assoc,← Complex.exp_add]
    simp
  have ht : ‖(1-A) * Complex.exp (a*L)‖ ≤ K * Real.exp (d*L) := by
    rw [norm_mul,Complex.norm_exp]
    have hle : (a*L).re ≤ d*L := by simpa using mul_le_mul_of_nonneg_right ha.le hL.le
    exact mul_le_mul hA (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le ((norm_nonneg _).trans hA)
  rw [he,norm_mul,Complex.norm_exp]
  apply (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hr ht)) (Real.exp_pos _).le).trans
  rw [← add_mul,mul_left_comm,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCK
  simp
  linarith only [mul_le_mul_of_nonneg_right hs hL.le]

/-- Uniform exponential convergence after factoring out the leading exponential. -/
lemma uniform_asymptotic (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (hc : ContinuousAt P z)
    (hsg : ∀ᶠ w in 𝓝 z, Single h p w (P w) d) (hd : d ≠ 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ w in 𝓝 z, ∀ L : ℝ, 0 < L →
      ‖Complex.exp (-P w*L) * Z h p L w - amplitude h p w (P w)‖ ≤
        C * Real.exp (-δ*L) := by
  let a : ℂ := ↑(d-1)
  have ha : a.re < d := sub_lt_self _ zero_lt_one
  obtain ⟨c,C,hdc,_,hC,hb⟩ := uniform_bound hh hw hp hp' hc hsg hd ha
  have hs := hsg.self_of_nhds
  obtain ⟨m,hm,hm'⟩ := exists_between hs.inside
  have hA := amplitude_cont hc (root_ne hs.nonzero hs.root) hs.simple
  let K := ‖1-amplitude h p z (P z)‖ + 1
  have hK : 0 < C+K := by unfold K; positivity
  have hAw : ∀ᶠ w in 𝓝 z, ‖1-amplitude h p w (P w)‖ < K :=
    (continuousAt_const.sub hA).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  refine ⟨m-d,C+K,sub_pos.mpr hm,hK,?_⟩
  filter_upwards [hsg,hb,hAw,((Complex.continuous_re.tendsto _).comp hc).eventually
    (eventually_gt_nhds hm')] with w hw₀ hw₁ hw₂ hw₃
  intro L hL
  refine error_bound ha (by rw [add_sub_cancel]; exact hw₃.le) hw₂.le ?_ hK.le hL
  refine shift_bound hdc hC hL (residual_continuous hl w _ _)
    ?_ (fun _ => regular_analytic hw₀ ha) hw₁.2.2
  intro q hq
  exact residual_transform hl hw₀ ha (hq.symm ▸ hw₁.1) (hq.symm ▸ hw₁.2.1)

lemma joint_limit (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) (hc : ContinuousAt P z)
    (hsg : ∀ᶠ w in 𝓝 z, Single h p w (P w) d) (hd : d ≠ 0) :
    Tendsto (fun t : ℝ × ℂ => Complex.exp (-P t.2*t.1) * Z h p t.1 t.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (amplitude h p z (P z))) := by
  obtain ⟨δ,C,hδ,_,hb⟩ := uniform_asymptotic hh hw hp hp' hl hc hsg hd
  have hs := hsg.self_of_nhds
  have hA := amplitude_cont hc (root_ne hs.nonzero hs.root) hs.simple
  have hl₁ : Tendsto (fun t : ℝ × ℂ => C * Real.exp (-δ*t.1)) (atTop ×ˢ 𝓝 z) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_fst.const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))).const_mul C
  have hl₂ : Tendsto (fun t : ℝ × ℂ =>
      Complex.exp (-P t.2*t.1) * Z h p t.1 t.2 - amplitude h p t.2 (P t.2))
      (atTop ×ˢ 𝓝 z) (𝓝 0) := by
    apply squeeze_zero_norm' _ hl₁
    filter_upwards [(eventually_gt_atTop (0:ℝ)).prod_mk hb] with x hx
    exact hx.2 x.1 hx.1
  have hl₃ : Tendsto (fun t : ℝ × ℂ => amplitude h p t.2 (P t.2)) (atTop ×ˢ 𝓝 z)
      (𝓝 (amplitude h p z (P z))) := hA.tendsto.comp tendsto_snd
  simpa only [sub_add_cancel,zero_add] using hl₂.add hl₃

lemma log_rate {A : ℂ}
    (ht : Tendsto (fun L : ℝ => Complex.exp (-s*L) * Z h p L z) atTop (𝓝 A))
    (ha : A ≠ 0) :
    Tendsto (fun L : ℝ => Real.log ‖Z h p L z‖ / L) atTop (𝓝 s.re) := by
  have hlog := (ht.norm.log (norm_ne_zero_iff.mpr ha)).div_atTop
    (show Tendsto (fun L : ℝ => L) atTop atTop from tendsto_id)
  have hl := hlog.add_const s.re
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [ht.eventually_ne ha,eventually_gt_atTop (0:ℝ)] with L hL hL'
  have hz := right_ne_zero_of_mul hL
  rw [norm_mul,Complex.norm_exp,Real.log_mul (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr hz),Real.log_exp]
  simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero]
  field_simp
  ring

lemma zero_free {A : ℂ} (ht : Tendsto
    (fun t : ℝ × ℂ => Complex.exp (-P t.2*t.1) * Z h p t.1 t.2)
      (atTop ×ˢ 𝓝 z) (𝓝 A)) (ha : A ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ L : ℝ in atTop, ∀ w ∈ Metric.ball z r, Z h p L w ≠ 0 := by
  obtain ⟨T,hT,U,hU,he⟩ := mem_prod_iff.mp (ht.eventually_ne ha)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r,hr,?_⟩
  filter_upwards [hT] with L hL
  intro w hw
  exact right_ne_zero_of_mul (Set.prod_subset_iff.mp he L hL w (hr' hw))

end
end MayerRatios.Barrier.Dominance

namespace MayerRatios.Barrier

open Filter Topology Dominance

/-- Local asymptotics at a simple dominant root give the exponential rate and exclude zeros. -/
theorem dominant {h p : ℝ} (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hl : Laplace h p) {z s : ℂ} (hz : z ≠ 0) (hd : Leads h p z s) :
    Tendsto (fun L : ℝ => Real.log ‖Z h p L z‖ / L) atTop (𝓝 s.re) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ L : ℝ in atTop, ∀ w ∈ Metric.ball z r, Z h p L w ≠ 0 := by
  obtain ⟨P,d,he,hc,hd₀,_,hsg⟩ := stable hh hw hp hp' hz hd
  have ht := joint_limit hh hw hp hp' hl hc hsg hd₀
  have hs := hsg.self_of_nhds
  have ha : amplitude h p z (P z) ≠ 0 :=
    div_ne_zero hz (mul_ne_zero (root_ne hz hs.root) hs.simple)
  refine ⟨?_,zero_free ht ha⟩
  rw [← he]
  apply log_rate _ ha
  exact ht.comp (tendsto_id.prodMk (tendsto_const_nhds (x := z)))

end MayerRatios.Barrier
