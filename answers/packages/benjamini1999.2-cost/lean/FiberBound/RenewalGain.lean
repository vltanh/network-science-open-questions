module

public import FiberBound.RenewalSeparation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

namespace Renewal

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- Degree at the group identity in a bond configuration. -/
def degree (e : G ≃ V) (S : Finset G) (B : V → V → Prop) : ℝ :=
  ∑ s ∈ S, if B (e 1) (e s) then (1:ℝ) else 0

/-- Count every internal edge of a finite cell and retain the original bonds
on the infinite components. Sparsity makes the two contributions disjoint. -/
def augmented (R : V → V → Prop) (e : G ≃ V) (S : Finset G)
    (B : V → V → Prop) (A : V → Finset V) : ℝ :=
  induced R (A (e 1)) (e 1) + if marked B (e 1) then degree e S B else 0

variable [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → V → V → Prop}
    {A : Ω → V → Finset V}

/-- A joint invariant law of the original bonds and finite pieces.
Each piece carries at most one vertex of the original infinite components. -/
structure Coupling (R : V → V → Prop) (e : G ≃ V) (μ : Measure Ω)
    (B : Ω → V → V → Prop) (A : Ω → V → Finset V) : Prop extends Law R e μ B where
  partition : ∀ ω, cells (A ω)
  read : readable A
  pin : ∀ ω v, sparse (marked (B ω)) (A ω v)
  joint : ∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
    (∀ ω v w, B (τ ω) (move e g v) (move e g w) ↔ B ω v w) ∧
    (∀ ω v, A (τ ω) (move e g v) = (A ω v).map (move e g).toEmbedding)

lemma degree_int [IsProbabilityMeasure μ] (hm : ∀ v w, MeasurableSet {ω | B ω v w})
    (e : G ≃ V) (S : Finset G) : Integrable (fun ω => degree e S (B ω)) μ := by
  refine integrable_finsetSum S fun s _ => ?_
  have h : Measurable (fun ω => if B ω (e 1) (e s) then (1:ℝ) else 0) :=
    Measurable.ite (hm _ _) measurable_const measurable_const
  exact Integrable.of_bound h.aestronglyMeasurable 1 (.of_forall (fun ω => by split <;> simp))

lemma Coupling.augmented_int [Countable V] [IsProbabilityMeasure μ]
    (h : Coupling R e μ B A) (he : cayley R e S) :
    Integrable (fun ω => augmented R e S (B ω) (A ω)) μ := by
  have hi := h.read.int (μ := μ) (e 1) (fun K => induced R K (e 1)) _
    (fun _ => he.bound _ _)
  exact hi.add ((degree_int h.measurable e S).indicator
    (measurableSet_setOfPred.mpr (h.toLaw.mark_measurable (e 1))))

lemma Law.degree_le (h : Law R e μ B) (he : cayley R e S) (ω : Ω) :
    degree e S (B ω) ≤ augmented R e S (B ω) (h.pieces ω) := by
  unfold augmented
  split
  · exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  · rename_i hf
    rw [add_zero,he.degree]
    refine sum_le_sum fun s _ => ?_
    rw [one_mul]
    by_cases hp : B ω (e 1) (e s)
    · have hw := (mem_components h.cut_finite ω (e 1) (e s)).mpr
        (ReflTransGen.single ⟨hp,hf⟩)
      simp [hp,Law.pieces,hw]
    · rw [ite_eq_right hp]
      split <;> norm_num

/-- Independent random priorities merge a permissible pair of pieces with
positive probability. This gain only depends on the original law. -/
lemma Law.gain [Countable V] [Infinite V] [IsProbabilityMeasure μ]
    (h : Law R e μ B) (he : cayley R e S) (hp : μ.real {ω | marked (B ω) (e 1)} < 1) :
    ∃ (Z : Type) (_m : MeasurableSpace Z) (ν : Measure Z)
      (B' : Z → V → V → Prop) (A : Z → V → Finset V),
      IsProbabilityMeasure ν ∧ Coupling R e ν B' A ∧
      μ.real {ω | marked (B ω) (e 1)} = ν.real {z | marked (B' z) (e 1)} ∧
      (∫ ω, degree e S (B ω) ∂μ) < ∫ z, augmented R e S (B' z) (A z) ∂ν := by
  obtain ⟨s,hs,K,hK,hp'⟩ := h.boundary he hp
  have hk : K.Nonempty := ⟨_,hK⟩
  let Z := Ω × (G → ℝ)
  let ν := μ.prod (priorities G)
  let B' (z : Z) := B z.1
  let F (z : Z) := h.pieces z.1
  let D (z : Z) := sample e K z.2
  let T (z : Z) := thin (marked (B' z)) (D z)
  let A (z : Z) := merge (F z) (T z)
  have ht (z : Z) : cells (T z) := thin_cells _ (sample_cells e hk z.2)
  have hr : readable F := fun v E => (h.pieces_readable v E).preimage measurable_fst
  have hd : readable D := fun v E => (sample_readable e hk v E).preimage measurable_snd
  have hr' : readable T :=
    thin_readable (I := fun z => marked (B' z))
      (fun v => (h.mark_measurable v).comp measurable_fst) hd
  have hj (g : G) : ∃ τ : Z ≃ᵐ Z, MeasurePreserving τ ν ν ∧
      (∀ z v w, B' (τ z) (move e g v) (move e g w) ↔ B' z v w) ∧
      (∀ z v, A (τ z) (move e g v) = (A z v).map (move e g).toEmbedding) := by
    obtain ⟨τ,hτ,hg⟩ := h.shift g
    refine ⟨τ.prodCongr (actOnLabels (Equiv.mulLeft g)),hτ.prod (priority_move _),
      fun z => hg z.1,?_⟩
    intro z v
    exact merge_map _ (h.pieces_map τ _ hg z.1)
      (thin_map _ (marked_map _ (hg z.1)) (sample_equiv e hk g z.2)) v
  have hc : Coupling R e ν B' A := by
    refine ⟨⟨fun z => h.bonds z.1,fun v w => (h.measurable v w).preimage measurable_fst,
      ?_⟩,fun z => (h.pieces_cells z.1).merge (ht z),hr.merge hr',
      fun z => h.sparse_merge z.1 (D z),hj⟩
    intro g
    obtain ⟨τ,hτ,hg,_⟩ := hj g
    exact ⟨τ,hτ,hg⟩
  refine ⟨Z,inferInstance,ν,B',A,inferInstance,hc,?_,?_⟩
  · have eq : {z : Z | marked (B' z) (e 1)} =
        {ω | marked (B ω) (e 1)} ×ˢ (Set.univ : Set (G → ℝ)) := by
      ext z
      exact ⟨fun hz => ⟨hz,trivial⟩,fun hz => hz.1⟩
    rw [eq,Measure.real,Measure.real,Measure.prod_prod,measure_univ,mul_one]
  · let f (z : Z) := degree e S (B' z)
    let g (z : Z) := augmented R e S (B' z) (A z)
    have hi : Integrable f ν := degree_int hc.measurable e S
    have hi' : Integrable g ν := hc.augmented_int he
    have hge (z : Z) : 0 ≤ (g-f) z := by
      apply sub_nonneg.mpr
      refine (h.degree_le he z.1).trans (add_le_add_left ?_ _)
      exact Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ ((h.pieces_cells z.1).le_merge (ht z) _)))
    have hpos : 0 < ∫ z, (g-f) z ∂ν := by
      rw [integral_pos_iff_support_of_nonneg hge (hi'.sub hi)]
      let E := {ω | ¬marked (B ω) (e 1) ∧ e s ∉ h.pieces ω (e 1) ∧
        K = h.pieces ω (e 1) ∪ h.pieces ω (e s)}
      let H := {η | sample e K η (e 1) = K}
      have hprob : 0 < ν (E ×ˢ H) := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_pos hp'.ne' (sample_exact e K hK).ne'
      refine hprob.trans_le (measure_mono ?_)
      rintro ⟨ω,η⟩ ⟨⟨hf,hsep,hE⟩,hH⟩
      have heq : T (ω,η) (e 1) = h.pieces ω (e 1) ∪ h.pieces ω (e s) := by
        have hd' : D (ω,η) (e 1) = h.pieces ω (e 1) ∪ h.pieces ω (e s) :=
          Eq.trans hH hE
        change thin (marked (B ω)) (D (ω,η)) (e 1) = _
        rw [thin,hd',ite_eq_left (h.sparse_union ω _ _ hf)]
      have hg := merge_gain he hs (h.pieces_cells ω) (ht (ω,η)) hsep heq
      exact (sub_pos.mpr ((h.degree_le he ω).trans_lt (add_lt_add_left hg _))).ne'
    have hmean : (∫ z, f z ∂ν) = ∫ ω, degree e S (B ω) ∂μ := by
      simpa only [probReal_univ,one_smul] using integral_fun_fst (ν := priorities G) (μ := μ)
        (fun ω => degree e S (B ω))
    rw [← hmean]
    simp only [Pi.sub_apply] at hpos
    rw [integral_sub hi' hi,sub_pos] at hpos
    exact hpos

end Renewal
end FiberBound
