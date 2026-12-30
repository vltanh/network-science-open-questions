module

public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Set

variable {h p : ℝ} {z s : ℂ}

lemma analyticB (h p : ℝ) (s : ℂ) : AnalyticAt ℂ (B h p) s := by
  unfold B
  exact (analyticAt_const.mul analyticAt_id.neg.cexp).add
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id).cexp)

@[simp] lemma B_zero (h p : ℝ) : B h p 0 = 1 := by simp [B]

def activity (h p : ℝ) (s : ℂ) := s / B h p s

def critical (h p : ℝ) (s : ℂ) := B h p s - s * deriv (B h p) s

lemma H_ne (hs : H h p z s = 0) : B h p s ≠ 0 := by
  intro hb
  have h0 : s = 0 := by simpa [H,hb] using hs
  simp [h0] at hb

lemma activity_eq (hs : H h p z s = 0) : activity h p s = z :=
  (div_eq_iff (H_ne hs)).2 (sub_eq_zero.mp hs)

lemma H_activity (hb : B h p s ≠ 0) : H h p (activity h p s) s = 0 :=
  sub_eq_zero.mpr (div_mul_cancel₀ s hb).symm

lemma analyticActivity (hb : B h p s ≠ 0) : AnalyticAt ℂ (activity h p) s :=
  analyticAt_id.div (analyticB h p s) hb

lemma activity_deriv (hb : B h p s ≠ 0) :
    deriv (activity h p) s = critical h p s / B h p s ^ 2 := by
  change deriv ((fun t : ℂ => t) / B h p) s = _
  simpa [critical] using
    ((hasDerivAt_id' s).div (analyticB h p s).differentiableAt.hasDerivAt hb).deriv

lemma derivH (hpole : H h p z s = 0) :
    deriv (H h p z) s = critical h p s / B h p s := by
  rw [show deriv (H h p z) s = 1 - z * deriv (B h p) s from
    ((hasDerivAt_id' s).sub ((analyticB h p s).differentiableAt.hasDerivAt.const_mul z)).deriv,
    ← activity_eq hpole, critical, activity]
  field_simp [H_ne hpole]

lemma meagre_projection {E : Type} [TopologicalSpace E]
    [SecondCountableTopology E] (S : Set E) (q : E → ℂ)
    (hl : ∀ x ∈ S, ∃ C : Set ℂ, IsNowhereDense C ∧ ∀ᶠ y in 𝓝 x, y ∈ S → q y ∈ C) :
    IsMeagre (q '' S) := by
  have hcov (x : S) : ∃ C : Set ℂ, IsNowhereDense C ∧
      ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, q y ∈ C := by
    obtain ⟨C,hC,hx⟩ := hl x x.property
    have hm : ∀ᶠ y : S in 𝓝 x, q y ∈ C :=
      (continuous_subtypeVal.continuousAt.eventually hx).mono fun y hy => hy y.property
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hm
    exact ⟨C,hC,U,ho,hu,fun _ h => hU h⟩
  choose C hC U hU hx hc using hcov
  obtain ⟨T,ht,ht'⟩ := isLindelof_univ.elim_countable_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  apply (isMeagre_biUnion ht (f := C) (fun x _ => (hC x).isMeagre)).mono
  rintro _ ⟨x,hxs,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (ht' (mem_univ (⟨x,hxs⟩ : S)))
  obtain ⟨hit,hiu⟩ := mem_iUnion.mp hi
  exact mem_iUnion₂.mpr ⟨i,hit,hc i _ hiu⟩

lemma critical_meagre (h p : ℝ) :
    IsMeagre (activity h p '' {s | critical h p s = 0}) := by
  apply meagre_projection
  intro s _
  refine ⟨{activity h p s},isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton _),?_⟩
  have ha : AnalyticOnNhd ℂ (critical h p) univ :=
    fun w _ => (analyticB h p w).sub (analyticAt_id.mul (analyticB h p w).deriv)
  rcases (ha s (mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with hz|hz
  · have he := ha.eqOn_of_preconnected_of_eventuallyEq
      (g := fun _ => (0:ℂ)) (fun _ _ => analyticAt_const) isPreconnected_univ
      (mem_univ s) hz (mem_univ 0)
    simp [critical] at he
  · filter_upwards [eventually_nhdsWithin_iff.mp hz] with y hy hm
    by_cases e : y = s
    · simp [e]
    exact (hy e hm).elim

lemma activity_branch (hb : B h p s ≠ 0) (hr : critical h p s ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f (activity h p s) ∧
      (∀ᶠ t in 𝓝 s, f (activity h p t) = t) ∧
      ∀ᶠ z in 𝓝 (activity h p s), H h p z (f z) = 0 := by
  have ha := analyticActivity hb
  have hd : deriv (activity h p) s ≠ 0 := by
    rw [activity_deriv hb]
    exact div_ne_zero hr (pow_ne_zero _ hb)
  let f := HasStrictDerivAt.localInverse _ _ _ ha.hasStrictDerivAt hd
  have hf : AnalyticAt ℂ f (activity h p s) := ha.analyticAt_localInverse hd
  have hl := ha.hasStrictDerivAt.eventually_left_inverse hd
  refine ⟨f,hf,hl,?_⟩
  have hne := (analyticB h p s).continuousAt.eventually_ne hb
  have hf' : Tendsto f (𝓝 (activity h p s)) (𝓝 s) := by
    have h' := hf.continuousAt.tendsto
    rwa [show f (activity h p s) = s from hl.self_of_nhds] at h'
  filter_upwards [hf'.eventually hne, ha.hasStrictDerivAt.eventually_right_inverse hd] with w hw he
  simpa only [show activity h p (f w) = w from he] using H_activity hw

end
end MayerRatios.Barrier
