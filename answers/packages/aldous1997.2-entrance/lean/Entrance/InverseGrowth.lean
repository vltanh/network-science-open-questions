module

public import Entrance.ForwardBase
public import Entrance.BrownianShift
public import Mathlib.Probability.Process.FiniteDimensionalLaws

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

namespace Inverse

open Driver Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {t u s : ℝ}

def small (k : ℕ) (z : ℝ≥0 → ℝ) :=
  ∃ N : ℕ, ∀ q : ℚ, (N:ℝ) < q → |z (1/(q:ℝ).toNNReal)| ≤ 1 / (k+1:ℝ)

theorem small_meas (k : ℕ) : MeasurableSet {z | small k z} := by
  rw [show {z | small k z} = ⋃ N : ℕ, ⋂ q : ℚ,
      {z : ℝ≥0 → ℝ | (N:ℝ) < q → |z (1/(q:ℝ).toNNReal)| ≤ 1 / (k+1:ℝ)} by
      ext z; simp [small]]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).imp (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply _)) measurable_const)

theorem small_from_continuity {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0) (k : ℕ) :
    small k (fun s => f s) := by
  have h : Tendsto (fun t : ℝ => f (1/t)) atTop (𝓝 0) := by
    simpa only [one_div,h0,Function.comp_def] using (hc.tendsto (0:ℝ)).comp tendsto_inv_atTop_zero
  obtain ⟨u,hu⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp h (1/(k+1:ℝ)) (by positivity))
  obtain ⟨N,hN⟩ := exists_nat_gt u
  refine ⟨N, fun q hq => ?_⟩
  have hq' : (0:ℝ) ≤ q := (Nat.cast_nonneg N).trans hq.le
  dsimp only
  rw [NNReal.coe_div, NNReal.coe_one, Real.coe_toNNReal _ hq']
  simpa [Real.dist_eq] using (hu q (hN.trans hq).le).le

theorem small_inverse (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : IsPreBrownianReal (fun u ω => B ω u) μ) :
    ∀ᵐ ω ∂μ, ∀ k, small k (fun s => s * B ω ((1/s:ℝ≥0):ℝ)) := by
  let X := fun (ω : Ω) (s : ℝ≥0) => B ω s
  let Y := fun (ω : Ω) (s : ℝ≥0) => (s:ℝ) * B ω ((1/s:ℝ≥0):ℝ)
  have hx : Measurable X := Measurable.of_eval fun _ => hm.eval
  have hy : Measurable Y := Measurable.of_eval fun _ => measurable_const.mul hm.eval
  have he : μ.map X = μ.map Y := by
    apply (map_eq_iff_forall_finset_map_restrict_eq
      (X := fun t => fun ω => X ω t) (Y := fun t => fun ω => Y ω t)
      hx.aemeasurable hy.aemeasurable).mpr
    exact fun I => (hb.hasLaw I).map_eq.trans (hb.inv.hasLaw I).map_eq.symm
  apply ae_all_iff.mpr
  intro k
  apply ae_of_ae_map hy.aemeasurable (p := small k)
  rw [← he, ae_map_iff hx.aemeasurable (small_meas k)]
  filter_upwards [hb.eval_zero_ae_eq_zero] with ω hω
  exact small_from_continuity (hc ω) hω k

theorem sublinear_of_small {f : ℝ → ℝ} (hc : Continuous f)
    (h : ∀ k, small k (fun s => s * f ((1/s:ℝ≥0):ℝ))) :
    Tendsto (fun t => f t/t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).exists
  let δ := 1 / (k+1:ℝ)
  change δ < ε at hk
  obtain ⟨N,hN⟩ := h k
  have h' : ∀ q : ℚ, (N:ℝ) < q → |f q| ≤ δ * q := by
    intro q hq
    have hq' : (0:ℝ) < q := (Nat.cast_nonneg N).trans_lt hq
    have hw := hN q hq
    simp only [one_div, inv_inv, NNReal.coe_inv, Real.coe_toNNReal _ hq'.le,
      inv_mul_eq_div, abs_div, abs_of_pos hq'] at hw
    rw [← one_div] at hw
    exact (div_le_iff₀ hq').mp hw
  let U := Set.Ioi (N:ℝ) ∩ {x : ℝ | δ*x < |f x|}
  have hU : IsOpen U := isOpen_Ioi.inter (isOpen_lt (continuous_const.mul continuous_id) hc.abs)
  filter_upwards [eventually_gt_atTop (N:ℝ)] with x hx
  have hx' : 0 < x := (Nat.cast_nonneg N).trans_lt hx
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx']
  refine lt_of_le_of_lt ((div_le_iff₀ hx').mpr ?_) hk
  by_contra! hn
  obtain ⟨q,hq⟩ := Rat.denseRange_cast.exists_mem_open hU ⟨x,hx,hn⟩
  exact hq.2.not_ge (h' q hq.1)

theorem late_bound {f : ℝ → ℝ} (h : Tendsto (fun u => f u/u) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ u in atTop, |f u| ≤ δ * u := by
  filter_upwards [Metric.tendsto_nhds.mp h δ hδ,eventually_gt_atTop (0:ℝ)] with u hu hu'
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hu'] at hu
  exact ((div_lt_iff₀ hu').mp hu).le

def AboveLines (f : ℝ → ℝ) := ∀ c : ℝ, ∀ᶠ u in atTop, c*u ≤ f u

omit [MeasurableSpace Ω] in
theorem parabolic_growth {ω : Ω} (h : Tendsto (fun u => B ω u/u) atTop (𝓝 0)) (t : ℝ) :
    AboveLines (basePath B t ω) := by
  intro c
  filter_upwards [late_bound h one_pos,eventually_ge_atTop (2*(t+1+c)),
    eventually_ge_atTop (0:ℝ)] with u hu hu' hu''
  unfold basePath
  linarith [(abs_le.mp hu).2, mul_le_mul_of_nonneg_right hu' hu'']

theorem grows {f : ℝ → ℝ} (h : AboveLines f) : Tendsto f atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [h 1, eventually_ge_atTop c] with u hu hc
  linarith

omit [MeasurableSpace Ω] in
theorem spread {ω : Ω} (h : Tendsto (fun u => B ω u/u) atTop (𝓝 0)) (t r : ℝ)
    (hr : 0 < r) :
    Tendsto (fun u => basePath B t ω (u+r) - basePath B t ω u) atTop atTop := by
  have hl := late_bound h (show 0 < r/4 by positivity)
  have h' : Tendsto (fun u : ℝ => r/2*u) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  refine tendsto_atTop.mpr fun c => ?_
  filter_upwards [hl,(tendsto_atTop_add_const_right atTop r tendsto_id).eventually hl,
    h'.eventually (eventually_ge_atTop (c+t*r))] with u hu hv hw
  unfold basePath
  simp only [id] at hv
  linarith [(abs_le.mp hu).1, (abs_le.mp hv).2, sq_nonneg r]

theorem passage_nonneg (f : ℝ → ℝ) (s : ℝ) : 0 ≤ passage f s := by
  unfold passage
  by_cases h : {u | 0 ≤ u ∧ s ≤ running f u}.Nonempty
  · exact le_csInf h (fun _ hu => hu.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]

theorem passage_slow {f : ℝ → ℝ} (hc : Continuous f) (hf : AboveLines f) :
    Tendsto (fun s => passage f s / s) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε/2
  have hδ : 0 < δ := by unfold δ; positivity
  have ha : Tendsto (fun s : ℝ => δ*s) atTop atTop := tendsto_id.const_mul_atTop hδ
  filter_upwards [ha.eventually (hf δ⁻¹), eventually_gt_atTop (0:ℝ)] with s hs hs'
  rw [inv_mul_cancel_left₀ hδ.ne'] at hs
  have hδs : 0 ≤ δ*s := by positivity
  have he : s ≤ running f (δ*s) := hs.trans
    (le_csSup (isCompact_Icc.bddAbove_image hc.continuousOn) ⟨_,⟨hδs,le_rfl⟩,rfl⟩)
  have hp : passage f s ≤ δ*s :=
    csInf_le ⟨0,fun _ hu => hu.1⟩ ⟨hδs,he⟩
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (div_nonneg (passage_nonneg f s) hs'.le)]
  exact ((div_le_iff₀ hs').mpr hp).trans_lt (by unfold δ; linarith)

end Inverse

end Forward
end Entrance
