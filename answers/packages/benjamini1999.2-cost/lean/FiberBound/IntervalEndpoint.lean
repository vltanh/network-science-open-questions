module

public import FiberBound.IntervalCompact

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound.Interval

open MeasureTheory Renewal Relation

variable {G V : Type} [Group G] {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

def encode (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (r : ℝ) (η : V → ℝ) : Config V :=
  fun p => decide (point e S R r η p.1 p.2)

lemma encode_meas [Countable V] (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (r : ℝ) :
    Measurable (encode R e S r) := by
  refine Measurable.of_eval fun p => measurable_to_bool ?_
  simpa [Set.preimage,encode] using point_meas e S R r p.1 p.2

lemma edge_encode (he : cayley R e S) (r : ℝ) (η : V → ℝ) :
    edge R (encode R e S r η) = bonds (point e S R r η) := by
  ext v w
  simp only [edge,encode,decide_eq_true_eq,bonds]
  refine and_iff_right_of_imp ?_
  rintro (h|h)
  · exact (arrow_spec h).1
  · exact he.symmetric (arrow_spec h).1

lemma transport_encode (he : cayley R e S) (g : G) (r : ℝ) :
    (transport e g) ∘ (encode R e S r) =
      (encode R e S r) ∘ (actOnLabels (move e g)) := by
  funext η p
  obtain ⟨v,w⟩ := p
  obtain ⟨v,rfl⟩ := (move e g).surjective v
  obtain ⟨w,rfl⟩ := (move e g).surjective w
  rw [Function.comp_apply,Function.comp_apply,transport_apply]
  simp only [encode,point_move e S g (he.move_iff g)]

lemma point_stationary (he : cayley R e S) (r : ℝ) :
    stationary e (priorities V) (point e S R r) :=
  fun g => ⟨_,priority_move (move e g),point_move e S g (he.move_iff g) r⟩

lemma encoded_mean [Countable V] (he : cayley R e S) (r : ℝ) :
    (∫ η, degree e S (edge R (encode R e S r η)) ∂priorities V) ≤ 2 := by
  have hi := degree_int (μ := priorities V) (point_meas e S R r) e S
  have h : (∫ η, degree e S (point e S R r η) ∂priorities V) ≤ 1 := by
    have hb := integral_mono hi (integrable_const (1:ℝ)) (fun η => by
      rw [point,arrow_degree]
      split <;> norm_num)
    simpa using hb
  simp_rw [edge_encode he]
  rw [double_degree he (point_meas e S R r) (point_stationary he r)
    (fun _ _ _ => arrow_asymm)]
  linarith

/-- A trapped finite set containing the root must contain a flag almost surely. -/
lemma trap_bound [Infinite V] (he : cayley R e S) (K : Finset V) (hk : e 1 ∈ K)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    (priorities V).real ((encode R e S (1-p)) ⁻¹' trapped R e S K) ≤ p*K.card := by
  have hr : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hr' : 1-p < 1 := sub_lt_self _ hp
  have hin : (encode R e S (1-p)) ⁻¹' trapped R e S K ≤ᵐ[priorities V] (quiet K (1-p))ᶜ := by
    filter_upwards [near_ae (full he) hr hr'] with η hη
    obtain ⟨n,hn⟩ := hη
    intro ht hq
    have hc := (mem_trapped he).mp ht
    rw [edge_encode he] at hc
    obtain ⟨w,hw,hm⟩ := arrow_closed he (fun _ _ h => h)
      (fun v hv y h => hc v hv y (Or.inl h)) hk hn
    exact (not_lt.mpr (mem_quiet.mp hq w hw)) hm
  have hmono : (priorities V).real ((encode R e S (1-p)) ⁻¹' trapped R e S K) ≤
      (priorities V).real (quiet K (1-p))ᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hin)
  refine hmono.trans ?_
  rw [measureReal_compl (quiet_measurable _ _),probReal_univ,
    quiet_prob _ _ hr hr'.le,sub_eq_add_neg 1 p]
  linarith only [one_add_mul_le_pow (show -2 ≤ -p by linarith) K.card]

variable [Countable V]

lemma trial [Infinite V] (he : cayley R e S) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ ν, feasible R e S p ν := by
  let F := encode R e S (1-p)
  have hf := encode_meas R e S (1-p)
  let ν := (priorities V).toProbabilityMeasure.map F
  have hν : (ν : Measure (Config V)) = (priorities V).map F := by
    unfold ν
    rw [ProbabilityMeasure.toMeasure_map,Measure.coe_toProbabilityMeasure]
  refine ⟨ν,fun g => ?_,?_,fun K hk => ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,hν,Measure.map_map (transport e g).measurable hf,
      transport_encode he,←Measure.map_map hf (actOnLabels (move e g)).measurable,
      (priority_move _).map_eq]
  · rw [hν,integral_map hf.aemeasurable (degree_continuous R e S).measurable.aestronglyMeasurable]
    exact encoded_mean he _
  · rw [hν,measureReal_def,Measure.map_apply hf (trapped_clopen _ _ _ _).isOpen.measurableSet]
    exact trap_bound he K hk hp hp'

lemma no_traps (he : cayley R e S) {ν : ProbabilityMeasure (Config V)} (h : feasible R e S 0 ν) :
    ∀ᵐ x ∂(ν : Measure (Config V)), marked (edge R x) (e 1) := by
  have hall : ∀ᵐ x ∂(ν : Measure (Config V)), ∀ K : Finset V, e 1 ∈ K → x ∉ trapped R e S K := by
    refine ae_all_iff.mpr fun K => ae_all_iff.mpr fun hk => ?_
    rw [ae_iff]
    simp only [not_not,Set.ofPred_mem_eq]
    rw [← measureReal_eq_zero_iff]
    exact le_antisymm (by simpa using h.2.2 K hk) ENNReal.toReal_nonneg
  refine hall.mono fun x hx hf => ?_
  have hv : e 1 ∈ hf.toFinset := hf.mem_toFinset.mpr ReflTransGen.refl
  refine hx _ hv ((mem_trapped he).mpr fun v hv w hw => ?_)
  exact hf.mem_toFinset.mpr ((show ReflTransGen _ _ _ from hf.mem_toFinset.mp hv).tail hw)

omit [Countable V] in
lemma transport_preserving {ν : ProbabilityMeasure (Config V)} (h : feasible R e S 0 ν) (g : G) :
    MeasurePreserving (transport e g) (ν : Measure (Config V)) (ν : Measure (Config V)) := by
  have h' := congrArg ProbabilityMeasure.toMeasure (h.1 g)
  rw [ProbabilityMeasure.toMeasure_map] at h'
  exact ⟨(transport e g).measurable,h'⟩

lemma infinite_components (he : cayley R e S) {ν : ProbabilityMeasure (Config V)}
    (h : feasible R e S 0 ν) :
    ∀ᵐ x ∂(ν : Measure (Config V)), ∀ v, marked (edge R x) v := by
  refine ae_all_iff.mpr fun v => ?_
  obtain ⟨g,rfl⟩ := e.surjective v
  have ha := (transport_preserving h g⁻¹).quasiMeasurePreserving.ae (no_traps he h)
  refine ha.mono fun x hx => (marked_map _ (edge_move he g⁻¹ x) (e g)).mp ?_
  rw [show move e g⁻¹ (e g) = e 1 by simp [move_apply]]
  exact hx

/-- At vanishing flag intensity there is a law with infinite components
almost surely and mean degree exactly two. -/
lemma endpoint [Infinite V] (he : cayley R e S) : (2:ℝ) ∈ rootScores R e S 1 := by
  obtain ⟨ν,h⟩ := limit_law (trial he)
  let μ := (ν : Measure (Config V))
  let c := ∫ x, degree e S (edge R x) ∂μ
  have hc : c ∈ rootScores R e S 1 := by
    refine ⟨Config V,inferInstance,μ,edge R,inferInstance,?_,?_,?_,?_,rfl⟩
    · exact fun _ _ _ h => ⟨h.1,he.symmetric h.1,Or.symm h.2⟩
    · exact fun v w => (edge_clopen R v w).isOpen.measurableSet
    · exact fun g => ⟨_,transport_preserving h g,edge_move he g⟩
    · have hw : {x | marked (edge R x) (e 1)} =ᵐ[μ] Set.univ :=
        ae_eq_univ.mpr (ae_iff.mp ((infinite_components he h).mono fun _ hx => hx (e 1)))
      change 1 = μ.real {x | marked (edge R x) (e 1)}
      rw [measureReal_congr hw,probReal_univ]
  have hc' : 2 = c := le_antisymm (by simpa using lower he hc) h.2.1
  rw [hc']
  exact hc

end FiberBound.Interval
