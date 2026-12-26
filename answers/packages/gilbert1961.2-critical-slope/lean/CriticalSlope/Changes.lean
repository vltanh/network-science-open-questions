module

public import CriticalSlope.Adapt

@[expose] public section

open MeasureTheory

namespace CriticalSlope

variable {I A : Type*} [DecidableEq I] [MeasurableSpace A]
variable {E : Set (I → A)} {T : ℕ} (P : Plan E T)
variable [Fintype I] (ν : I → Measure A) [∀ i, IsProbabilityMeasure (ν i)]

def seenAt (t : ℕ) (i : I) : Set (I → A) := {x | i ∈ P.seen t x}

def fresh (t : ℕ) (i : I) := seenAt P (t+1) i \ seenAt P t i

def loss (F : Set (I → A)) (t : ℕ) : Set (Samples I A) := {p | p.1 ∈ E ∧ hybrid P t p ∉ F}

def dropAt (F : Set (I → A)) (t : ℕ) : Set (Samples I A) :=
  {p | hybrid P t p ∈ F ∧ hybrid P (t+1) p ∉ F}

theorem measurable_seen {t : ℕ} (ht : t ≤ T) (i : I) : MeasurableSet (seenAt P t i) := by
  have eq : seenAt P t i = ⋃ s : Finset I, {x | P.seen t x = s} ∩ {x | i ∈ s} := by
    ext x
    simp [seenAt]
  rw [eq]
  refine MeasurableSet.iUnion fun s => (P.fibers t ht s).inter ?_
  by_cases h : i ∈ s <;> simp [h]

theorem fresh_prob {t : ℕ} (ht : t < T) (i : I) :
    (Measure.pi ν).real (fresh P t i) =
      (Measure.pi ν).real (seenAt P (t+1) i) - (Measure.pi ν).real (seenAt P t i) := by
  have sub : seenAt P t i ⊆ seenAt P (t+1) i := by
    intro x h
    change i ∈ P.seen t x at h
    change i ∈ P.seen (t+1) x
    rcases P.one t ht x with eq | ⟨j,_,eq⟩
    · rwa [eq]
    rw [eq]
    exact Finset.mem_insert_of_mem h
  exact measureReal_sdiff sub (measurable_seen P ht.le i)

variable {F : Set (I → A)} (hF : MeasurableSet F)

include hF in
theorem last_loss :
    (three (Measure.pi ν)).real (loss P F T) =
      (Measure.pi ν).real E * (1 - (Measure.pi ν).real F) := by
  have m : MeasurableSet (loss P F T) :=
    (P.event.preimage measurable_fst).inter (hybrid_event P hF le_rfl).compl
  rw [adaptive_rotation P ν le_rfl m]
  have eq : {p : Samples I A | rotate (P.seen T p.1) p ∈ loss P F T} =
      E ×ˢ (Fᶜ ×ˢ (Set.univ : Set (I → A))) := by
    ext p
    let s := P.seen T p.1
    have a := rotate_agrees s p
    have b := P.causal T le_rfl _ _ a
    have c := P.decides _ _ a
    change ((rotate s p).1 ∈ E ∧ hybrid P T (rotate s p) ∉ F) ↔ _
    unfold hybrid
    rw [c,b,rotate_mix]
    simp
  rw [eq,measureReal_prod_prod,measureReal_prod_prod,probReal_compl_eq_one_sub hF]
  simp

include hF in
theorem change_cost {t : ℕ} (ht : t < T) :
    (three (Measure.pi ν)).real (dropAt P F t) ≤
      ∑ i, (Measure.pi ν).real (fresh P t i) *
        ((Measure.pi ν).prod (Measure.pi ν)).real (Drops F i) := by
  have m : MeasurableSet (dropAt P F t) :=
    (hybrid_event P hF ht.le).inter (hybrid_event P hF ht).compl
  rw [adaptive_rotation P ν ht.le m]
  let W := fun i => fresh P t i ×ˢ Drops F i
  have sub : {p : Samples I A | rotate (P.seen t p.1) p ∈ dropAt P F t} ⊆ ⋃ i, W i := by
    intro p h
    let s := P.seen t p.1
    have a := rotate_agrees s p
    have b := P.causal t ht.le _ _ a
    have c := P.next t ht _ _ a
    change hybrid P t (rotate s p) ∈ F ∧ hybrid P (t+1) (rotate s p) ∉ F at h
    unfold hybrid at h
    rw [b,c,rotate_mix] at h
    rcases P.one t ht p.1 with eq | ⟨i,hi,eq⟩
    · rw [eq, rotate_mix] at h
      exact (h.2 h.1).elim
    rw [eq,rotate_step _ _ hi] at h
    apply Set.mem_iUnion.mpr
    refine ⟨i, ⟨⟨?_, hi⟩, h⟩⟩
    change i ∈ P.seen (t+1) p.1
    rw [eq]
    exact Finset.mem_insert_self _ _
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le W).trans ?_)
  simp only [W, three, measureReal_prod_prod, le_refl]

end CriticalSlope
