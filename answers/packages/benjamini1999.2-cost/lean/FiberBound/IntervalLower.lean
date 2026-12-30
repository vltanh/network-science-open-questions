module

public import FiberBound.IntervalBalance

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Interval

open MeasureTheory Renewal Filter

variable {G V Ω : Type} [Group G]
variable {R B : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- In an infinite component at least one flag is reachable almost surely. -/
lemma near_ae {v : V} (hv : marked B v) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᵐ η ∂priorities V, ∃ n, near B (flag r η) v n := by
  rw [ae_iff,←measureReal_eq_zero_iff]
  refine le_antisymm (ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr')
    (Eventually.of_forall fun n => ?_)) ENNReal.toReal_nonneg
  obtain ⟨K,hK,hn⟩ := Set.Infinite.exists_subset_card_eq hv n
  rw [←hn,←quiet_prob K r hr hr'.le]
  refine measureReal_mono fun η h => mem_quiet.mpr fun w hw => le_of_not_gt ?_
  exact fun h' => h (near_path (hK hw) h')

lemma outgoing [Countable V] (he : cayley R e S) (hb : ∀ v w, B v w → R v w)
    (hv : marked B (e 1)) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    r ≤ ∫ η, degree e S (point e S B r η) ∂priorities V := by
  have hm := quiet_measurable {e 1} r
  have hi : Integrable ((quiet {e 1} r).indicator (1 : (V → ℝ) → ℝ)) (priorities V) :=
    (integrable_const _).indicator hm
  have eq : (∫ η, (quiet {e 1} r).indicator (1 : (V → ℝ) → ℝ) η ∂priorities V) = r := by
    rw [integral_indicator_one hm,quiet_prob _ _ hr hr'.le,card_singleton,pow_one]
  refine eq.ge.trans (integral_mono_ae hi (degree_int (point_meas e S B r) e S) ?_)
  filter_upwards [near_ae hv hr hr'] with η hη
  by_cases h : η ∈ quiet {e 1} r
  · have hu : ¬flag r η (e 1) := not_lt.mpr (mem_quiet.mp h _ (mem_singleton_self _))
    rw [Set.indicator_of_mem h,Pi.one_apply,point,arrow_degree,
      ite_eq_left (choices_nonempty he hb hη hu)]
  · rw [Set.indicator_of_notMem h]
    exact degree_nonneg _ _ _

section

variable [Countable V] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {D : Ω → V → V → Prop}

def joint (e : G ≃ V) (S : Finset G) (D : Ω → V → V → Prop) (r : ℝ)
    (z : Ω × (V → ℝ)) (v w : V) := point e S (D z.1) r z.2 v w ∧ marked (D z.1) v

omit [IsProbabilityMeasure μ] in
lemma joint_meas (h : Law R e μ D) (S : Finset G) (r : ℝ) (v w : V) :
    MeasurableSet {z | joint e S D r z v w} :=
  (arrow_meas (Ω := Ω × (V → ℝ)) (D := fun z => D z.1) (P := fun z => flag r z.2)
    (fun v w => (h.measurable v w).preimage measurable_fst)
    (fun v => (flag_meas r v).comp measurable_snd) e S v w).inter
    ((measurableSet_setOfPred.mpr (h.mark_measurable v)).preimage measurable_fst)

omit [Countable V] in
lemma joint_shift (h : Law R e μ D) (S : Finset G) (r : ℝ) :
    stationary e (μ.prod (priorities V)) (joint e S D r) := by
  intro g
  obtain ⟨τ,hτ,hg⟩ := h.shift g
  exact ⟨τ.prodCongr (actOnLabels (move e g)),hτ.prod (priority_move _),
    fun z v w => and_congr (point_move e S g (hg z.1) r z.2 v w)
      (marked_map _ (hg z.1) v)⟩

lemma expected_outgoing (he : cayley R e S) (h : Law R e μ D) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    r * μ.real {ω | marked (D ω) (e 1)} ≤
      ∫ z, degree e S (joint e S D r z) ∂μ.prod (priorities V) := by
  let E := {ω | marked (D ω) (e 1)}
  have hm : MeasurableSet E := measurableSet_setOfPred.mpr (h.mark_measurable _)
  have hi : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hm
  have hj := degree_int (μ := μ.prod (priorities V)) (joint_meas h S r) e S
  rw [integral_prod _ hj,←integral_indicator_one hm,←integral_const_mul]
  refine integral_mono (hi.const_mul r) hj.integral_prod_left fun ω => ?_
  by_cases hw : ω ∈ E
  · rw [Set.indicator_of_mem hw,Pi.one_apply,mul_one]
    refine (outgoing he (fun _ _ h' => (h.bonds ω _ _ h').1) hw hr hr').trans_eq ?_
    refine integral_congr_ae (.of_forall fun η => sum_congr rfl fun s _ => ?_)
    change marked (D ω) (e 1) at hw
    by_cases hp : point e S (D ω) r η (e 1) (e s) <;> simp [joint,hp,hw]
  · rw [Set.indicator_of_notMem hw,mul_zero]
    exact integral_nonneg fun _ => degree_nonneg _ _ _

omit [Countable V] [IsProbabilityMeasure μ] in
lemma incidence (h : Law R e μ D) (S : Finset G) (r : ℝ) (z : Ω × (V → ℝ)) :
    degree e S (bonds (joint e S D r z)) ≤
      {ω | marked (D ω) (e 1)}.indicator (fun ω => degree e S (D ω)) z.1 := by
  have hb (s : G) (hw : bonds (joint e S D r z) (e 1) (e s)) :
      D z.1 (e 1) (e s) ∧ marked (D z.1) (e 1) := by
    rcases hw with ⟨hw,hm⟩|⟨hw,hm⟩
    · exact ⟨(arrow_spec hw).1,hm⟩
    · have he := (arrow_spec hw).1
      exact ⟨(h.bonds z.1 _ _ he).2,(h.along z.1 (.single he)).mp hm⟩
  by_cases ht : marked (D z.1) (e 1)
  · rw [Set.indicator_of_mem (show z.1 ∈ {ω | marked (D ω) (e 1)} from ht)]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : bonds (joint e S D r z) (e 1) (e s)
    · simp [hs,(hb s hs).1]
    · rw [ite_eq_right hs]
      split <;> norm_num
  · rw [Set.indicator_of_notMem (show z.1 ∉ {ω | marked (D ω) (e 1)} from ht)]
    exact le_of_eq (sum_eq_zero fun s _ => ite_eq_right fun hs => ht (hb s hs).2)

lemma lower_at (he : cayley R e S) (h : Law R e μ D) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    2 * (r * μ.real {ω | marked (D ω) (e 1)}) ≤
      ∫ ω in {ω | marked (D ω) (e 1)}, degree e S (D ω) ∂μ := by
  let E := {ω | marked (D ω) (e 1)}
  let f := E.indicator (fun ω => degree e S (D ω))
  have hE : MeasurableSet E := measurableSet_setOfPred.mpr (h.mark_measurable _)
  have hi : Integrable f μ := (degree_int h.measurable _ _).indicator hE
  have hm : ∀ v w, MeasurableSet {z | bonds (joint e S D r z) v w} :=
    fun v w => (joint_meas h S r v w).union (joint_meas h S r w v)
  have heq : (∫ z : Ω × (V → ℝ), f z.1 ∂μ.prod (priorities V)) =
      ∫ ω in E, degree e S (D ω) ∂μ := by
    rw [integral_fun_fst f,probReal_univ,one_smul,←integral_indicator hE]
  refine (mul_le_mul_of_nonneg_left (expected_outgoing he h hr hr') (by norm_num)).trans ?_
  rw [←double_degree he (joint_meas h S r) (joint_shift h S r)
    (fun _ _ _ a b => arrow_asymm a.1 b.1),←heq]
  exact integral_mono (degree_int hm e S) (hi.comp_fst _) (incidence h S r)

/-- The degree contribution from the infinite components alone is at least twice
their density. -/
lemma conditional (he : cayley R e S) (h : Law R e μ D) :
    2 * μ.real {ω | marked (D ω) (e 1)} ≤
      ∫ ω in {ω | marked (D ω) (e 1)}, degree e S (D ω) ∂μ := by
  let E := {ω | marked (D ω) (e 1)}
  have hsub : Set.Ico (0:ℝ) 1 ⊆ {r | 2 * (r*μ.real E) ≤ ∫ ω in E, degree e S (D ω) ∂μ} :=
    fun _ hr => lower_at he h hr.1 hr.2
  have hc := closure_minimal hsub (isClosed_le (by fun_prop) continuous_const)
  rw [closure_Ico zero_ne_one] at hc
  have ht : 2 * (1*μ.real E) ≤ ∫ ω in E, degree e S (D ω) ∂μ :=
    hc (Set.mem_Icc.mpr ⟨zero_le_one,le_rfl⟩)
  rwa [one_mul] at ht

end

lemma lower [Countable V] (he : cayley R e S) {θ z : ℝ} (hz : z ∈ rootScores R e S θ) :
    2*θ ≤ z := by
  obtain ⟨Ω,m,μ,D,hμ,hb,hm,hs,hθ,rfl⟩ := hz
  have h : Law R e μ D := ⟨hb,hm,hs⟩
  rw [hθ]
  refine (conditional he h).trans ?_
  exact setIntegral_le_integral (degree_int hm e S) (.of_forall fun _ => degree_nonneg _ _ _)

end FiberBound.Interval
