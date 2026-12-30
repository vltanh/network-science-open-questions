module

public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace MayerRatios.Barrier.Dominance

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {h p d : ℝ} {z s : ℂ}

/-- Pole data on a closed right half-plane. -/
structure Single (h p : ℝ) (z s : ℂ) (d : ℝ) : Prop where
  nonzero : z ≠ 0
  root : H h p z s = 0
  simple : deriv (H h p z) s ≠ 0
  inside : d < s.re
  unique : ∀ t : ℂ, d ≤ t.re → H h p z t = 0 → t = s

def amplitude (h p : ℝ) (z s : ℂ) := z / (s * deriv (H h p z) s)

lemma B_analytic (h p : ℝ) (s : ℂ) : AnalyticAt ℂ (B h p) s := by
  unfold B
  fun_prop

lemma H_analytic (h p : ℝ) (z s : ℂ) : AnalyticAt ℂ (H h p z) s :=
  analyticAt_id.fun_sub (analyticAt_const.fun_mul (B_analytic h p s))

lemma deriv_H (h p : ℝ) (z s : ℂ) :
    deriv (H h p z) s = 1 - z * deriv (B h p) s :=
  ((hasDerivAt_id s).sub
    ((B_analytic h p s).differentiableAt.hasDerivAt.const_mul z)).deriv

lemma H_zero (h p : ℝ) (z : ℂ) : H h p z 0 = -z := by
  simp [H,B]

lemma root_ne (hz : z ≠ 0) (hr : H h p z s = 0) : s ≠ 0 := by
  intro he
  rw [he,H_zero,neg_eq_zero] at hr
  exact hz hr

lemma B_bound (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hs : d ≤ s.re) : ‖B h p s‖ ≤ Real.exp (2*|d|) := by
  have h₁ : ‖Complex.exp (-s)‖ ≤ Real.exp (2*|d|) := by
    rw [Complex.norm_exp,Real.exp_le_exp,Complex.neg_re]
    linarith [neg_le_abs d,abs_nonneg d]
  have h₂ : ‖Complex.exp (-(1+(h:ℂ))*s)‖ ≤ Real.exp (2*|d|) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    simp
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 1+h by positivity),
      mul_le_mul_of_nonneg_left (neg_le_abs d) (show 0 ≤ 1+h by positivity),
      mul_le_mul_of_nonneg_right hw (abs_nonneg d)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg hp.le,
    show ‖1-(p:ℂ)‖ = 1-p by rw [← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hp')]]
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp')]

private lemma local_root (hz : z ≠ 0) (hd : Leads h p z s) :
    ∃ P : ℂ → ℂ, P z = s ∧ ContinuousAt P z ∧ (∀ᶠ w in 𝓝 z, H h p w (P w) = 0) ∧
      ∀ᶠ t in 𝓝 s, ∀ w, H h p w t = 0 → t = P w := by
  have hr := sub_eq_zero.mp hd.1
  have hs := root_ne hz hd.1
  have hb : B h p s ≠ 0 := by
    intro h₀
    rw [h₀,mul_zero] at hr
    exact hs hr
  let φ := id / B h p
  have hv : φ s = z := (div_eq_iff hb).mpr hr
  have ha := B_analytic h p s
  have hdφ := (hasStrictDerivAt_id s).div ha.hasStrictDerivAt hb
  have hn : (1 * B h p s - id s * deriv (B h p) s) / B h p s ^ 2 ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hb)
    rw [id_eq,show (1 * B h p s - s * deriv (B h p) s) =
      B h p s * deriv (H h p z) s by
        rw [deriv_H]
        linear_combination -deriv (B h p) s * hr]
    exact mul_ne_zero hb hd.2.1
  let P := hdφ.localInverse φ _ _ hn
  have hL : ∀ᶠ t in 𝓝 s, P (φ t) = t := hdφ.eventually_left_inverse hn
  have hR : ∀ᶠ w in 𝓝 (φ s), φ (P w) = w := hdφ.eventually_right_inverse hn
  have hc : ContinuousAt P (φ s) := (hdφ.to_localInverse hn).hasDerivAt.continuousAt
  have hp := hL.self_of_nhds
  rw [hv] at hR hc hp
  have hn' := ha.continuousAt.eventually_ne hb
  refine ⟨P,hp,hc,?_,?_⟩
  · have ht : Tendsto P (𝓝 z) (𝓝 s) := hp ▸ hc.tendsto
    filter_upwards [hR,ht.eventually hn'] with w hw hne
    exact sub_eq_zero.mpr ((div_eq_iff hne).mp hw)
  filter_upwards [hL,hn'] with t ht hne
  intro w hw
  have e : φ t = w := (div_eq_iff hne).mpr (sub_eq_zero.mp hw)
  rw [← e,ht]

/-- Compactness makes a pointwise exclusion uniform over possible roots. -/
lemma compact_transfer {X Y : Type} [TopologicalSpace Y] {l : Filter X}
    {K : Set Y} (hk : IsCompact K) {Q : X → Y → Prop}
    (h : ∀ t ∈ K, ∀ᶠ y : X × Y in l ×ˢ 𝓝 t, Q y.1 y.2) :
    ∀ᶠ x in l, ∀ t ∈ K, Q x t := by
  have ha : ∀ᶠ y : X × Y in l ×ˢ 𝓝ˢ K, Q y.1 y.2 :=
    hk.mem_prod_nhdsSet_of_forall h
  exact ha.curry.mono fun x hx => hx.self_of_nhdsSet

private lemma exclusion {P : ℂ → ℂ} (hd : Leads h p z s)
    (hu : ∀ᶠ t in 𝓝 s, ∀ w, H h p w t = 0 → t = P w) (M : ℝ) :
    ∀ᶠ a in 𝓝 (s.re,z), ∀ t ∈ Metric.closedBall (0:ℂ) M,
      a.1 ≤ t.re → H h p a.2 t = 0 → t = P a.2 := by
  apply compact_transfer (isCompact_closedBall _ _)
  intro t _
  rw [← nhds_prod_eq]
  by_cases ht : t = s
  · subst t
    filter_upwards [(continuous_snd.tendsto ((s.re,z),s)).eventually hu] with x hx
    exact fun _ => hx x.1.2
  by_cases hr : H h p z t = 0
  · have hc : Continuous (fun x : (ℝ × ℂ) × ℂ => x.2.re) := by fun_prop
    have ha : Continuous (fun x : (ℝ × ℂ) × ℂ => x.1.1) := by fun_prop
    have he := (hc.tendsto ((s.re,z),t)).eventually_lt
      (ha.tendsto ((s.re,z),t)) (hd.2.2 t hr ht)
    filter_upwards [he] with x hx
    exact fun hle => (hx.not_ge hle).elim
  have hc : Continuous (fun x : (ℝ × ℂ) × ℂ => H h p x.1.2 x.2) := by
    unfold H B
    fun_prop
  filter_upwards [(hc.tendsto ((s.re,z),t)).eventually_ne hr] with x hx
  exact fun _ he => (hx he).elim

lemma simple_cont {P : ℂ → ℂ} (hc : ContinuousAt P z) (h p : ℝ) :
    ContinuousAt (fun w => deriv (H h p w) (P w)) z := by
  simp_rw [deriv_H]
  exact continuousAt_const.sub (continuousAt_id.mul
    ((B_analytic h p _).deriv.continuousAt.comp hc))

lemma amplitude_cont {P : ℂ → ℂ} (hc : ContinuousAt P z)
    (hs : P z ≠ 0) (hs' : deriv (H h p z) (P z) ≠ 0) :
    ContinuousAt (fun w => amplitude h p w (P w)) z :=
  continuousAt_id.div (hc.mul (simple_cont hc h p)) (mul_ne_zero hs hs')

lemma stable (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hz : z ≠ 0) (hd : Leads h p z s) :
    ∃ (P : ℂ → ℂ) (d : ℝ), P z = s ∧ ContinuousAt P z ∧ d ≠ 0 ∧ d < s.re ∧
      ∀ᶠ w in 𝓝 z, Single h p w (P w) d := by
  obtain ⟨P,he,hc,hr,hu⟩ := local_root hz hd
  let M := (‖z‖+1)*Real.exp (2*|s.re-1|)
  have hexc := exclusion hd hu M
  rw [nhds_prod_eq] at hexc
  have hn : ∀ᶠ d in 𝓝[<] s.re, d ≠ 0 := by
    by_cases hs : s.re = 0
    · rw [hs]
      have hlt : ∀ᶠ d in 𝓝[<] (0:ℝ), d < 0 := self_mem_nhdsWithin
      exact hlt.mono fun _ h => h.ne
    exact (eventually_ne_nhds hs).filter_mono nhdsWithin_le_nhds
  have hd' : ∀ᶠ d in 𝓝[<] s.re, s.re - 1 < d :=
    (eventually_gt_nhds (sub_lt_self _ zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hlt : ∀ᶠ d in 𝓝[<] s.re, d < s.re := self_mem_nhdsWithin
  obtain ⟨d,hd₀,hd₁,hd₂,hsep⟩ := (hn.and (hd'.and
    (hlt.and (hexc.curry.filter_mono nhdsWithin_le_nhds)))).exists
  refine ⟨P,d,he,hc,hd₀,hd₂,?_⟩
  have hder : deriv (H h p z) (P z) ≠ 0 := he.symm ▸ hd.2.1
  have hre : d < (P z).re := he.symm ▸ hd₂
  filter_upwards [eventually_ne_nhds hz,hr,(simple_cont hc h p).eventually_ne hder,
    ((Complex.continuous_re.tendsto _).comp hc).eventually (eventually_gt_nhds hre),
    (continuous_norm.tendsto z).eventually (eventually_lt_nhds (lt_add_one ‖z‖)),
    hsep] with w hw₀ hw₁ hw₂ hw₃ hw₄ hw₅
  refine ⟨hw₀,hw₁,hw₂,hw₃,fun t ht ht' => hw₅ t ?_ ht ht'⟩
  rw [Metric.mem_closedBall,dist_zero_right,sub_eq_zero.mp ht',norm_mul]
  exact mul_le_mul hw₄.le (B_bound hh hw hp hp' (hd₁.le.trans ht))
    (norm_nonneg _) (by positivity)

end
end MayerRatios.Barrier.Dominance
