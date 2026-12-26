module

public import CriticalSlope.Rotate

public section

open MeasureTheory

namespace CriticalSlope

variable {I A : Type*} [DecidableEq I] [MeasurableSpace A]
variable {E : Set (I → A)} {T : ℕ} (P : Plan E T)
variable [Fintype I] (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]

@[expose] def hybrid (t : ℕ) (p : Samples I A) := mix (P.seen t p.1) p.1 p.2.1

theorem hybrid_event {F : Set (I → A)} (hF : MeasurableSet F) {t : ℕ} (ht : t ≤ T) :
    MeasurableSet (hybrid P t ⁻¹' F) := by
  have cuts : hybrid P t ⁻¹' F = ⋃ s : Finset I,
      {p : Samples I A | P.seen t p.1 = s} ∩
      ((fun p : Samples I A => mix s p.1 p.2.1) ⁻¹' F) := by
    ext p
    simp [hybrid]
  rw [cuts]
  refine MeasurableSet.iUnion fun s =>
    ((P.fibers t ht s).preimage measurable_fst).inter (hF.preimage ?_)
  refine Measurable.of_eval fun i => ?_
  by_cases hi : i ∈ s
  · simp only [mix, ite_eq_left hi]
    exact (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  simp only [mix, ite_eq_right hi]
  exact (measurable_pi_apply i).comp measurable_fst

omit [Fintype I] in
theorem seen_rotate {t : ℕ} (ht : t ≤ T) (s : Finset I) (p : Samples I A) :
    P.seen t (rotate s p).1 = s ↔ P.seen t p.1 = s := by
  constructor
  · intro h
    have e : Agrees (P.seen t (rotate s p).1) (rotate s p).1 p.1 := by
      rw [h]
      exact fun i hi => (rotate_agrees s p i hi).symm
    exact (P.causal t ht _ _ e).trans h
  · intro h
    have e : Agrees (P.seen t p.1) p.1 (rotate s p).1 := by
      rw [h]
      exact rotate_agrees s p
    exact (P.causal t ht _ _ e).trans h

/-- The set of coordinates retained can be determined by the observed values. -/
theorem adaptive_rotation {t : ℕ} (ht : t ≤ T)
    {W : Set (Samples I A)} (m : MeasurableSet W) :
    (three (Measure.pi ν)).real W =
      (three (Measure.pi ν)).real {p | rotate (P.seen t p.1) p ∈ W} := by
  let S := fun s => {p : Samples I A | P.seen t p.1 = s}
  let f := fun s => S s ∩ W
  let g := fun s => rotate s ⁻¹' f s
  have mf (s) : MeasurableSet (f s) := ((P.fibers t ht s).preimage measurable_fst).inter m
  have mg (s) : MeasurableSet (g s) := (mf s).preimage (rotate_preserves ν s).measurable
  have eq (s) (p : Samples I A) :
      p ∈ g s ↔ P.seen t p.1 = s ∧ rotate s p ∈ W := by
    change (P.seen t (rotate s p).1 = s ∧ _) ↔ _
    rw [seen_rotate P ht]
  have lhs : W = ⋃ s, f s := by
    ext p
    simp [f,S]
  have rhs : {p | rotate (P.seen t p.1) p ∈ W} = ⋃ s, g s := by
    ext p
    simp only [Set.mem_ofPred, Set.mem_iUnion, eq]
    simp
  have df : Pairwise (Function.onFun Disjoint f) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun p a b => ne (a.1.symm.trans b.1)
  have dg : Pairwise (Function.onFun Disjoint g) := by
    intro i j ne
    refine Set.disjoint_left.mpr fun p a b => ne ?_
    exact ((eq i p).mp a).1.symm.trans ((eq j p).mp b).1
  calc
    _ = (three (Measure.pi ν)).real (⋃ s, f s) := congrArg _ lhs
    _ = ∑ s, (three (Measure.pi ν)).real (f s) := measureReal_iUnion_fintype df mf
    _ = ∑ s, (three (Measure.pi ν)).real (g s) := by
      apply Finset.sum_congr rfl
      exact fun s _ => ((rotate_preserves ν s).measureReal_preimage (mf s).nullMeasurableSet).symm
    _ = (three (Measure.pi ν)).real (⋃ s, g s) := (measureReal_iUnion_fintype dg mg).symm
    _ = _ := congrArg _ rhs.symm

end CriticalSlope
