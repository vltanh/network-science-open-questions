module

public import ReceiverTest.RareScale

@[expose] public section

namespace ReceiverTest.Rare

open Finset Margins MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical

noncomputable section

def phase (t x : ℝ) := Complex.exp ((t:ℂ)*(x:ℂ)*Complex.I)

lemma phase_norm (t x : ℝ) : ‖phase t x‖ = 1 := by
  rw [phase,← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]

lemma phase_distance (t x y : ℝ) : ‖phase t x - phase t y‖ = ‖phase t (x-y) - 1‖ := by
  have he : phase t x - phase t y = (phase t (x-y) - 1) * phase t y := by
    unfold phase
    rw [sub_mul,one_mul,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [he,norm_mul,phase_norm,mul_one]

variable {Ω : ℕ → Type} [∀ i, MeasurableSpace (Ω i)]
    [∀ i, Countable (Ω i)] [∀ i, MeasurableSingletonClass (Ω i)]
    (P : (i : ℕ) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]

lemma phase_integrable {E : Type} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
    (μ : Measure E) [IsProbabilityMeasure μ] (t : ℝ) (X : E → ℝ) :
    Integrable (fun ω => phase t (X ω)) μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (phase_norm _ _).le)

lemma phase_map {E : Type} [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
    (μ : Measure E) (t : ℝ) (X : E → ℝ) :
    charFun (μ.map X) t = ∫ ω, phase t (X ω) ∂μ := by
  rw [charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  rfl

lemma integral_small (Z : (i : ℕ) → Ω i → ℂ)
    (hb : ∀ i ω, ‖Z i ω‖ ≤ 2)
    (hz : Tendsto (fun w : Sigma Ω => ‖Z w.1 w.2‖) (whp P) (𝓝 0)) :
    Tendsto (fun i => ∫ ω, Z i ω ∂P i) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := hz.eventually (gt_mem_nhds (half_pos hε))
  rw [high] at he
  filter_upwards [he.eventually (gt_mem_nhds (by positivity : 0 < ε/4))] with i hi
  let A := {ω | ¬‖Z i ω‖ < ε/2}
  have ha : (P i).real A < ε/4 := hi
  let f := A.indicator (fun _ => (2:ℝ))
  have hf : Integrable f (P i) := (integrable_const _).indicator MeasurableSet.of_discrete
  have hg : Integrable (Z i) (P i) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
      (Eventually.of_forall (hb i))
  rw [dist_zero_right]
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  refine (integral_mono hg.norm (hf.add (integrable_const (ε/2))) ?_).trans_lt ?_
  · intro ω
    change ‖Z i ω‖ ≤ f ω + ε/2
    by_cases hw : ω ∈ A
    · rw [show f ω = 2 from Set.indicator_of_mem hw _]
      exact (hb _ _).trans (le_add_of_nonneg_right (by positivity))
    rw [show f ω = 0 from Set.indicator_of_notMem hw _,zero_add]
    exact le_of_lt (not_not.mp hw)
  simp only [Pi.add_apply]
  rw [integral_add hf (integrable_const _),integral_const,probReal_univ,one_smul]
  unfold f
  rw [integral_indicator_const _ MeasurableSet.of_discrete,smul_eq_mul]
  linarith

lemma transfer (X Y : (i : ℕ) → Ω i → ℝ) (ν : ProbabilityMeasure ℝ)
    (hd : Tendsto (fun w : Sigma Ω => X w.1 w.2 - Y w.1 w.2) (whp P) (𝓝 0))
    (hy : ∀ t : ℝ, Tendsto (fun i => charFun ((P i).map (Y i)) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    Tendsto (fun i => (⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (@nhds (ProbabilityMeasure ℝ) _ ν) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let Z := fun i ω => phase t (X i ω) - phase t (Y i ω)
  have hb (i ω) : ‖Z i ω‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [phase_norm,phase_norm]
    norm_num
  have hz : Tendsto (fun w : Sigma Ω => ‖Z w.1 w.2‖) (whp P) (𝓝 0) := by
    have hc : Continuous (fun x => ‖phase t x - 1‖) := by unfold phase;fun_prop
    have h₀ : ‖phase t 0 - 1‖ = 0 := by simp [phase]
    have ht := (hc.tendsto 0).comp hd
    rw [h₀] at ht
    exact ht.congr fun w => (phase_distance _ _ _).symm
  have h := (integral_small P Z hb hz).add (hy t)
  rw [zero_add] at h
  refine h.congr fun i => ?_
  simp only [ProbabilityMeasure.coe_mk,phase_map,Z]
  rw [integral_sub (phase_integrable _ _ _) (phase_integrable _ _ _),sub_add_cancel]

end

end ReceiverTest.Rare
