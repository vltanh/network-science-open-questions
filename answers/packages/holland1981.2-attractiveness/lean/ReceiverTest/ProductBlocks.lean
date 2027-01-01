module

public import ReceiverTest.Defs

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Matching

variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Countable α] [Countable β] [Countable γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]

lemma map_real (P : Measure α) (f : α → β) (s : Set β) :
    (P.map f).real s = P.real (f ⁻¹' s) := by
  rw [Measure.real_def,Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
  rfl

omit [Countable β] [MeasurableSingletonClass β] in
lemma map_probability (P : Measure α) [IsProbabilityMeasure P] (f : α → β) :
    IsProbabilityMeasure (P.map f) := by
  constructor
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

omit [Countable α] [MeasurableSingletonClass α] in
lemma product_event (P : Measure α) (f : α → β) (g : α → γ) (h : IndepFun f g P)
    (s : Set β) (t : Set γ) :
    P.real {x | f x ∈ s ∧ g x ∈ t} = P.real {x | f x ∈ s} * P.real {x | g x ∈ t} := by
  have he := h.measure_inter_preimage_eq_mul s t (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet
  change P.real (f ⁻¹' s ∩ g ⁻¹' t) = P.real (f ⁻¹' s) * P.real (g ⁻¹' t)
  simp only [Measure.real_def,he,ENNReal.toReal_mul]

variable {ι κ : Type} [Fintype ι]

lemma eval_event (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (s : Set α) : (Measure.pi μ).real {ω | ω i ∈ s} = (μ i).real s := by
  rw [← (measurePreserving_eval μ i).map_eq, map_real]
  rfl

lemma eval_pair (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (i j : ι) (h : i ≠ j) (s t : Set α) :
    (Measure.pi μ).real {ω | ω i ∈ s ∧ ω j ∈ t} = (μ i).real s * (μ j).real t := by
  have hind : iIndepFun (fun i (ω : ι → α) => ω i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  exact (product_event (Measure.pi μ) (fun ω => ω i) (fun ω => ω j) (hind.indepFun h) s t).trans
    (congrArg₂ (·*·) (eval_event μ i s) (eval_event μ j t))

omit [Fintype ι] [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] in
private lemma restricted_event (S : Finset ι) (E : Set (ι → α))
    (h : ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (ω ∈ E ↔ ω' ∈ E)) :
    ∃ V : Set (S → α), (fun (ω : ι → α) (i : S) => ω i) ⁻¹' V = E := by
  refine ⟨(fun (ω : ι → α) (i : S) => ω i) '' E,?_⟩
  ext ω
  constructor
  · rintro ⟨ν,hν,he⟩
    exact (h ν ω (fun i hi => congrFun he ⟨i,hi⟩)).mp hν
  · exact fun hω => ⟨ω,hω,rfl⟩

omit [Countable β] [MeasurableSingletonClass β] in
lemma product_blocks (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (B : κ → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (f : κ → (ι → α) → β)
    (hf : ∀ i ω ω', (∀ j ∈ B i, ω j = ω' j) → f i ω = f i ω') :
    iIndepFun f (Measure.pi μ) := by
  have hind : iIndepFun (fun i (ω : ι → α) => ω i) (Measure.pi μ) :=
    iIndepFun_pi (μ := μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [iIndepFun_iff]
  intro s E hE
  have hp (i) (hi : i ∈ s) (x y) (h : ∀ j ∈ B i, x j = y j) : x ∈ E i ↔ y ∈ E i := by
    obtain ⟨S,_,hs⟩ := MeasurableSpace.measurableSet_comap.mp (hE i hi)
    rw [← hs,Set.mem_preimage,Set.mem_preimage,hf i x y h]
  clear hE
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpair : Disjoint (B i) (s.biUnion B) := by
      rw [disjoint_left]
      intro j hj hj'
      obtain ⟨k,hk,hjk⟩ := mem_biUnion.mp hj'
      exact disjoint_left.mp (hd i k (by rintro rfl; contradiction)) hj hjk
    obtain ⟨S,hS⟩ := restricted_event (B i) (E i) (hp i (mem_insert_self _ _))
    obtain ⟨T,hT⟩ := restricted_event (s.biUnion B) (⋂ k ∈ s, E k) (by
      intro x y h
      simp only [Set.mem_iInter]
      exact forall_congr' fun k => forall_congr' fun hk =>
        hp k (mem_insert_of_mem hk) x y fun j hj => h j (mem_biUnion.mpr ⟨k,hk,hj⟩))
    have h := (hind.indepFun_finset (B i) (s.biUnion B) hpair (fun i =>
      measurable_pi_apply i)).measure_inter_preimage_eq_mul S T
        (Set.to_countable _).measurableSet (Set.to_countable _).measurableSet
    rw [hS,hT] at h
    rw [prod_insert hi,← ih (fun k hk => hp k (mem_insert_of_mem hk))]
    simpa [Set.biInter_insert] using h

end Matching

end ReceiverTest
