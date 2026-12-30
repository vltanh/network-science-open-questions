module

public import FiberBound.RenewalGain

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

namespace Renewal

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- Open all internal bonds of a piece. Between marked vertices keep
an original bond only inside a common cell of the test partition. -/
def join (R B : V → V → Prop) (A T : V → Finset V) (v w : V) :=
  (R v w ∧ w ∈ A v) ∨ (B v w ∧ marked B v ∧ w ∈ T v)

/-- A path can stay inside its initial piece or travel between pieces
whose marked vertices lie in one test cell. -/
def via (B : V → V → Prop) (A T : V → Finset V) (v w : V) :=
  w ∈ A v ∨ ∃ i ∈ A v, marked B i ∧ ∃ j ∈ T i, marked B j ∧ w ∈ A j

namespace Coupling

variable [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → V → V → Prop}
    {A : Ω → V → Finset V} (h : Coupling R e μ B A)
include h

lemma via_step (ω : Ω) {T : V → Finset V} (ht : cells T) {v w u : V}
    (hw : via (B ω) (A ω) T v w)
    (hu : join R (B ω) (A ω) T w u) : via (B ω) (A ω) T v u := by
  rcases hu with ⟨_,ha⟩ | ⟨hb,hi,hu⟩
  · rcases hw with hw | ⟨i,hi,mi,j,hj,mj,hw⟩
    · exact Or.inl (by rw [← (h.partition ω).2 _ _ hw]; exact ha)
    · exact Or.inr ⟨i,hi,mi,j,hj,mj,by rw [← (h.partition ω).2 _ _ hw]; exact ha⟩
  · have mu := (h.toLaw.along ω (.single hb)).mp hi
    rcases hw with hw | ⟨i,hw,mi,j,hj,mj,hw'⟩
    · exact Or.inr ⟨w,hw,hi,u,hu,mu,(h.partition ω).1 _⟩
    · have hwj := h.pin ω j j ((h.partition ω).1 j) mj w hw' hi
      rw [hwj,ht.2 i j hj] at hu
      exact Or.inr ⟨i,hw,mi,u,hu,mu,(h.partition ω).1 _⟩

lemma finite (he : cayley R e S) (ω : Ω) {T : V → Finset V} (ht : cells T) :
    finiteBonds R (join R (B ω) (A ω) T) := by
  constructor
  · rintro v w (⟨hr,hw⟩ | ⟨hb,hi,hw⟩)
    · exact ⟨hr,Or.inl ⟨he.symmetric hr,((h.partition ω).mem_iff _ _).mp hw⟩⟩
    · exact ⟨(h.bonds ω v w hb).1,Or.inr ⟨(h.bonds ω v w hb).2,
        (h.toLaw.along ω (.single hb)).mp hi,(ht.mem_iff _ _).mp hw⟩⟩
  · intro v
    let K := A ω v ∪ (A ω v).biUnion fun i => (T i).biUnion (A ω)
    refine K.finite_toSet.subset fun w hw => ?_
    have hv : via (B ω) (A ω) T v w := by
      change ReflTransGen (join R (B ω) (A ω) T) v w at hw
      induction hw with
      | refl => exact Or.inl ((h.partition ω).1 _)
      | tail _ hu ih => exact h.via_step ω ht ih hu
    rcases hv with hw | ⟨i,hi,_,j,hj,_,hw⟩
    · exact mem_union_left _ hw
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,hw⟩⟩)

/-- The degree lost at a marked vertex is no greater than the number of
its neighbors outside its test cell. Unmarked vertices lose nothing. -/
lemma charge (he : cayley R e S) (ω : Ω) (T : V → Finset V) :
    augmented R e S (B ω) (A ω) ≤ degree e S (join R (B ω) (A ω) T) +
      (if marked (B ω) (e 1) then (1:ℝ) else 0) *
        (S.card - induced R (T (e 1)) (e 1)) := by
  unfold augmented
  by_cases hm : marked (B ω) (e 1)
  · rw [ite_eq_left hm,ite_eq_left hm,one_mul,he.degree,he.degree,degree,degree]
    rw [show (S.card : ℝ) = ∑ _s ∈ S, (1:ℝ) by simp,← sum_sub_distrib,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hr : R (e 1) (e s) := (he.2.2.2 _ _).mpr (by simpa)
    rw [one_mul]
    by_cases ha : e s ∈ A ω (e 1)
    · have hn : ¬B ω (e 1) (e s) := by
        intro hb
        have hx := h.pin ω _ _ ((h.partition ω).1 _) hm _ ha
          ((h.toLaw.along ω (.single hb)).mp hm)
        exact he.1 ((e.injective hx) ▸ hs)
      simp [ha,hn,join,hr]
      split <;> norm_num
    · simp [ha,join,hr,hm]
      split_ifs <;> simp_all
  · rw [ite_eq_right hm,ite_eq_right hm,zero_mul,add_zero,add_zero,he.degree,degree]
    refine sum_le_sum fun s hs => ?_
    have hr : R (e 1) (e s) := (he.2.2.2 _ _).mpr (by simpa)
    simp [join,hr,hm]

variable {Y : Type} [MeasurableSpace Y] {T : Y → V → Finset V}

lemma join_measurable [Countable V] (ht : readable T) (v w : V) :
    MeasurableSet {z : Ω × Y | join R (B z.1) (A z.1) (T z.2) v w} := by
  refine measurableSet_setOfPred.mpr (Measurable.or
    (measurable_const.and ((readable_mem h.read v w).comp measurable_fst)) ?_)
  exact ((measurableSet_setOfPred.mp (h.measurable v w)).comp measurable_fst).and
    (((h.toLaw.mark_measurable v).comp measurable_fst).and
      ((readable_mem ht v w).comp measurable_snd))

lemma join_invariant {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (he : cayley R e S) (g : G) (σ : Y ≃ᵐ Y) (hσ : MeasurePreserving σ ν ν)
    (hm : ∀ y v, T (σ y) (move e g v) = (T y v).map (move e g).toEmbedding) :
    ∃ τ : (Ω × Y) ≃ᵐ (Ω × Y), MeasurePreserving τ (μ.prod ν) (μ.prod ν) ∧
      ∀ z v w, join R (B (τ z).1) (A (τ z).1) (T (τ z).2) (move e g v) (move e g w) ↔
        join R (B z.1) (A z.1) (T z.2) v w := by
  obtain ⟨τ,hτ,hb,ha⟩ := h.joint g
  refine ⟨τ.prodCongr σ,hτ.prod hσ,fun z v w => ?_⟩
  change join R (B (τ z.1)) (A (τ z.1)) (T (σ z.2)) (move e g v) (move e g w) ↔ _
  simp only [join,he.move_iff,ha,hm,hb,mem_map_equiv,Equiv.symm_apply_apply,
    marked_map _ (hb z.1)]

end Coupling
end Renewal
end FiberBound
