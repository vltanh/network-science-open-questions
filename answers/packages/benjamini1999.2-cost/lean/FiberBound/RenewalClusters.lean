module

public import FiberBound.Merging

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory Relation

namespace Renewal

variable {V G Ω : Type} [Group G]
variable {R : V → V → Prop} {e : G ≃ V} {S : Finset G}

/-- A vertex is marked when its original open component is infinite. -/
def marked (A : V → V → Prop) (v : V) :=
  {w | ReflTransGen A v w}.Infinite

lemma marked_map {A A' : V → V → Prop} (π : Equiv.Perm V)
    (h : ∀ v w, A' (π v) (π w) ↔ A v w) (v : V) :
    marked A' (π v) ↔ marked A v := by
  have hf (u w : V) : A u w → A' (π u) (π w) := (h _ _).mpr
  have hb (u w : V) : A' u w → A (π.symm u) (π.symm w) := by
    simpa using (h (π.symm u) (π.symm w)).mp
  constructor
  · intro h' ht
    refine h' ((ht.image π).subset fun w hw => ⟨π.symm w,?_,π.apply_symm_apply _⟩)
    have hs : ReflTransGen A (π.symm (π v)) (π.symm w) :=
      ReflTransGen.lift π.symm hb _ _ hw
    simpa using hs
  · intro h' ht
    exact h' ((ht.image π.symm).subset fun w hw =>
      ⟨π w,ReflTransGen.lift π hf _ _ hw,π.symm_apply_apply _⟩)

/-- The part of the open graph on finite components, with all marked vertices isolated. -/
def cut (A : V → V → Prop) (v w : V) := A v w ∧ ¬marked A v

lemma cut_single {A : V → V → Prop} {v w : V}
    (hv : marked A v) (h : ReflTransGen (cut A) v w) : w = v := by
  induction h with
  | refl => rfl
  | tail _ ht ih => exact (ht.2 (ih.symm ▸ hv)).elim

lemma cut_subset (A : V → V → Prop) (v w : V) (h : ReflTransGen (cut A) v w) :
    ReflTransGen A v w := by
  induction h with
  | refl => exact .refl
  | tail _ ht ih => exact ih.tail ht.1

variable [MeasurableSpace Ω] {μ : Measure Ω} {B : Ω → V → V → Prop}

/-- Symmetry, measurability and translation invariance of a bond law. -/
structure Law (R : V → V → Prop) (e : G ≃ V) (μ : Measure Ω) (B : Ω → V → V → Prop) : Prop where
  bonds : ∀ ω v w, B ω v w → R v w ∧ B ω w v
  measurable : ∀ v w, MeasurableSet {ω | B ω v w}
  shift : ∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
    ∀ ω v w, B (τ ω) (move e g v) (move e g w) ↔ B ω v w

namespace Law

variable (h : Law R e μ B)
include h

lemma along (ω : Ω) {v w : V} (hw : ReflTransGen (B ω) v w) :
    marked (B ω) v ↔ marked (B ω) w := by
  let : Std.Symm (B ω) := ⟨fun v w h' => (h.bonds ω v w h').2⟩
  have hh := ReflTransGen.stdSymm.symm _ _ hw
  exact ⟨fun hv hf => hv (hf.subset fun _ hu => hh.trans hu),
    fun hv hf => hv (hf.subset fun _ hu => hw.trans hu)⟩

lemma cut_finite (ω : Ω) : finiteBonds R (cut (B ω)) := by
  refine ⟨fun v w hw => ⟨(h.bonds ω _ _ hw.1).1,(h.bonds ω _ _ hw.1).2,
    mt (h.along ω (.single hw.1)).mpr hw.2⟩,fun v => ?_⟩
  by_cases hv : marked (B ω) v
  · exact (Set.finite_singleton v).subset fun _ hw => cut_single hv hw
  · exact (not_not.mp hv : {w | ReflTransGen (B ω) v w}.Finite).subset
      (fun w hw => cut_subset _ _ w hw)

abbrev pieces := components h.cut_finite

lemma pieces_cells (ω : Ω) : cells (h.pieces ω) := components_cells h.cut_finite ω

lemma pieces_pin (ω : Ω) {v w : V} (hw : w ∈ h.pieces ω v) (ht : marked (B ω) v) :
    w = v := cut_single ht ((mem_components h.cut_finite _ _ _).mp hw)

lemma pieces_clear (ω : Ω) {v w : V} (hw : w ∈ h.pieces ω v) (ht : ¬marked (B ω) v) :
    ¬marked (B ω) w :=
  mt (h.along ω (cut_subset _ _ _ ((mem_components h.cut_finite _ _ _).mp hw))).mpr ht

lemma pieces_map (τ : Ω → Ω) (π : Equiv.Perm V)
    (hτ : ∀ ω v w, B (τ ω) (π v) (π w) ↔ B ω v w) (ω : Ω) (v : V) :
    h.pieces (τ ω) (π v) = (h.pieces ω v).map π.toEmbedding :=
  components_map h.cut_finite τ π
    (fun ω v w => and_congr (hτ ω v w) (not_congr (marked_map π (hτ ω) v))) ω v

variable [Countable V]

lemma connected_measurable (v w : V) : Measurable fun ω => ReflTransGen (B ω) v w := by
  simp only [connected_iff]
  refine Measurable.exists fun n => ?_
  induction n generalizing w with
  | zero => exact measurable_const
  | succ n ih =>
    exact Measurable.exists fun u => (ih u).and (measurableSet_setOfPred.mp (h.measurable u w))

lemma mark_measurable (v : V) : Measurable fun ω => marked (B ω) v := by
  have eq : (fun ω => marked (B ω) v) =
      fun ω => ¬∃ K : Finset V, ∀ w, ReflTransGen (B ω) v w → w ∈ K := by
    ext ω
    refine not_congr ⟨fun hf => ⟨hf.toFinset,fun w hw => hf.mem_toFinset.mpr hw⟩,?_⟩
    exact fun ⟨K,hK⟩ => K.finite_toSet.subset hK
  rw [eq]
  exact (Measurable.exists fun K => Measurable.forall fun w =>
    (h.connected_measurable v w).imp measurable_const).not

lemma cut_measurable (v w : V) : MeasurableSet {ω | cut (B ω) v w} :=
  measurableSet_setOfPred.mpr
    ((measurableSet_setOfPred.mp (h.measurable v w)).and (h.mark_measurable v).not)

lemma pieces_readable : readable h.pieces :=
  components_readable h.cut_finite h.cut_measurable

end Law
end Renewal

open Renewal

/-- Equation (2) `thm:zeroProfile`.
The zero-density slice is the finite-cluster problem. -/
theorem zeroProfile {G V : Type} [Group G] [Countable V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    rootScores R e S 0 = bondScores R e S := by
  ext z
  constructor
  · rintro ⟨Ω,m,μ,B,hμ,hb,hm,hs,hθ,rfl⟩
    have h : Law R e μ B := ⟨hb,hm,hs⟩
    refine ⟨Ω,m,μ,fun ω => cut (B ω),hμ,h.cut_finite,h.cut_measurable,?_,?_⟩
    · intro g
      obtain ⟨τ,hτ,he⟩ := hs g
      exact ⟨τ,hτ,fun ω v w => and_congr (he ω v w) (not_congr (marked_map _ (he ω) v))⟩
    · have ha : ∀ᵐ ω ∂μ, ¬marked (B ω) (e 1) := by
        rw [ae_iff]
        simp only [not_not]
        exact (measureReal_eq_zero_iff).mp hθ.symm
      exact integral_congr_ae (ha.mono fun ω hω => by simp [cut,hω])
  · rintro ⟨Ω,m,μ,B,hμ,hb,hm,hs,rfl⟩
    refine ⟨Ω,m,μ,B,hμ,fun ω => (hb ω).1,hm,hs,?_,rfl⟩
    have hh : {ω | {v | ReflTransGen (B ω) (e 1) v}.Infinite} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun ω h => h ((hb ω).2 _)
    rw [hh,measureReal_empty]

end FiberBound
